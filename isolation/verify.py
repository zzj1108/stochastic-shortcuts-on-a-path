"""Check Paper XX together with the exact Paper XIX dependency tree."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import shutil
import sys

here = Path(__file__).resolve().parent
base = here.parent / 'stability'
if __name__ == '__main__':
    if not (base/'StabilityMain.lean').is_file():
        raise SystemExit("Keep the sibling stability/ directory from the repository or the full archive.")
    with TemporaryDirectory(prefix="path-proofs-") as d:
        staging=Path(d)
        for folder in (base, here):
            for src in sorted(folder.glob('*.lean')):
                dst=staging/src.name
                if dst.exists():
                    raise ValueError(f"Duplicate module {src.name}")
                shutil.copyfile(src,dst)
        for name in ['verify.py','lake-manifest.json']:
            shutil.copyfile(base/name,staging/name)
        subprocess.run([sys.executable,str(staging/'verify.py'),*sys.argv[1:],
                        '--target','IsolationMain'],check=True)
