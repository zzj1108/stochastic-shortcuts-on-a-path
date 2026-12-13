"""Rebuild the paper's proofs with Lean 4.19.0 and the Python standard library."""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BUILTINS = {"Lean", "Std", "Init"}

def working_set(proc):
    if os.name != "nt":
        return 0
    import ctypes
    from ctypes import wintypes
    class Counters(ctypes.Structure):
        _fields_ = [("size",wintypes.DWORD),("faults",wintypes.DWORD)] + [
            (name,ctypes.c_size_t) for name in
            ("maxws","ws","maxpp","pp","maxnp","np","commit","maxcommit","private")]
    data = Counters()
    data.size = ctypes.sizeof(data)
    if ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(proc._handle),
                                                ctypes.byref(data), data.size):
        return data.private
    return 0

def read_graph(target):
    files, deps = {}, {}
    def visit(name):
        if name in files or name in BUILTINS:
            return
        path = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        source = path.read_text(encoding="utf-8")
        files[name] = path
        deps[name] = [x for line in re.findall(r"^import\s+([^\r\n]+)",source,re.M)
                      for x in line.split() if x not in BUILTINS]
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b", source):
            raise ValueError(f"Unexpected proof placeholder or primitive in {name}")
        for dep in deps[name]:
            visit(dep)
    visit(target)
    return files, deps

def priority(name):
    match = re.search(r"(?:RC|Row)(\d+)",name)
    if not match:
        return (0,0,name)
    n = int(match[1])
    return (1, n if n not in (14,38) else n/10, name)

def verify(args, directory):
    chosen = args.lean or shutil.which("lean")
    if not chosen:
        raise SystemExit("Lean 4.19.0 was not found. Set --lean to the Lean executable.")
    lean = str(Path(chosen).resolve())
    version = subprocess.check_output([lean,"--version"],cwd=ROOT,text=True).strip()
    if not re.search(r"\b4\.19\.0\b",version):
        raise ValueError(f"Expected Lean 4.19.0, got {version}")
    files,deps = read_graph(args.target)
    print(version, len(files),"modules",flush=True)
    directory.mkdir(parents=True,exist_ok=True)
    logs,states = directory/"logs",directory/"state"
    logs.mkdir(exist_ok=True)
    states.mkdir(exist_ok=True)
    digests = {}
    csv_digest = hashlib.sha256((ROOT/"thresholds.csv").read_bytes()).digest()
    def digest(name):
        if name not in digests:
            data = hashlib.sha256(version.encode()+files[name].read_bytes())
            if name == "Appendix.Index":
                data.update(csv_digest)
            for dep in deps[name]:
                data.update(digest(dep).encode())
            digests[name] = data.hexdigest()
        return digests[name]
    for name in files:
        digest(name)

    env = dict(os.environ, LEAN_PATH=str(directory))
    def run(name):
        obj = directory.joinpath(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        state = states/(name+".json")
        log = logs/(name+".txt")
        if state.exists() and obj.exists() and log.exists():
            old = json.loads(state.read_text(encoding="utf-8"))
            if old["digest"] == digests[name]:
                return old
        started = time.monotonic()
        peak = 0
        exceeded = False
        with log.open("wb") as stream:
            proc = subprocess.Popen([lean,"-j1","-o",str(obj),str(files[name].relative_to(ROOT))],
                     cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                     creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0))
            while proc.poll() is None:
                used = working_set(proc)
                peak = max(peak, used)
                special_limits = {"Thresholds": 4500, "Appendix.Index": 6500, "Paper": 6500}
                limit = max(args.memory_mib, special_limits.get(name, 0))
                if used > limit * 2**20:
                    proc.terminate()
                    exceeded = True
                time.sleep(0.22)
        output = log.read_text(encoding="utf-8",errors="replace")
        reports = re.findall(r"(depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
        expected = len(re.findall(r"^#print axioms\b",files[name].read_text(encoding="utf-8"),re.M))
        nonstandard = {x.strip() for _,group in reports for x in group.split(",") if x.strip()} - STANDARD_AXIOMS
        if (proc.returncode or exceeded or nonstandard or len(reports)!=expected
            or any(x in output for x in ("error:", "warning:", "sorryAx", "Lean.trustCompiler","Lean.ofReduceBool"))):
            raise RuntimeError(f"{name} exit={proc.returncode} memory_limit={exceeded} "
                               f"reports={len(reports)}/{expected} axioms={nonstandard}\n{output[-4000:]}")
        record = dict(digest=digests[name],seconds=round(time.monotonic()-started,2),
                      peak_mib=peak//2**20,reports=len(reports))
        state.write_text(json.dumps(record),encoding="utf-8")
        return record
    waiting,done,running,failed = set(files),{}, {}, []
    progress = directory/"progress.tsv"
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool, progress.open("a",encoding="utf-8") as status:
        while waiting or running:
            ready = sorted((n for n in waiting if all(dep in done for dep in deps[n])), key=priority)
            for name in ready[:args.jobs-len(running)]:
                waiting.remove(name)
                running[pool.submit(run,name)] = name
            if not running:
                break
            completed,_ = futures.wait(running,return_when=futures.FIRST_COMPLETED)
            for task in completed:
                name = running.pop(task)
                try:
                    record = task.result()
                    done[name] = record
                    status.write(f"{name}\t{record['seconds']}\t{record['peak_mib']}\n")
                    status.flush()
                    if ".Row" in name or len(done)%50==0 or name==args.target:
                        print(f"{len(done)}/{len(files)}  {name}", flush=True)
                except Exception as exc:
                    failed.append(str(exc))
                    print(str(exc),file=sys.stderr,flush=True)
    if failed or waiting:
        raise RuntimeError("\n".join(failed)+f"\n{len(waiting)} modules blocked")
    lines = [version, f"Target {args.target}", f"{len(done)} modules, {sum(d['reports'] for d in done.values())} axiom reports"]
    for name in sorted(done):
        lines.append(f"\n[{name}] sha256-input-tree={digests[name]}")
        lines.extend((logs/(name+".txt")).read_text(encoding="utf-8").splitlines())
    (directory/"build-log.txt").write_text("\n".join(lines)+"\n",encoding="utf-8")
    print("\n".join(lines[:3]),flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",help="path to Lean 4.19.0")
    parser.add_argument("--jobs",type=int,default=2,choices=range(1,9))
    parser.add_argument("--memory-mib",type=int,default=1350,
                        help="Windows memory cap for individual appendix proof blocks (MiB)")
    parser.add_argument("--build-dir",type=Path,help="empty directory for clean check; retain it to resume")
    parser.add_argument("--target",default="Paper",help="module name (default: entire paper)")
    args = parser.parse_args()
    if args.build_dir:
        verify(args,args.build_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="shortcut-lean-") as temp:
            verify(args,Path(temp))

