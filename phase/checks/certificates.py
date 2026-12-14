"""Read the published L, H and C lists and print an integer witness per discarded row."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
front = {}
for line in (here/"frontiers.txt").read_text().splitlines():
    if line.startswith("N "):
        _, order, count, length = line.split()
        d = front[int(order)] = {}
    else:
        row = list(map(int, line.split()))
        d[tuple(row[:3])] = tuple(row[3:])

def read_rows(line):
    return [tuple(map(int, group.split(","))) for group in re.findall("⟨([0-9,]+)⟩", line)]

def tests(w, rival, m, k, right):
    s,t,u = [a-b for a,b in zip(rival,w)]
    z = s*k*k+t*k*m+u*m*m
    return (u, k*t+2*m*u, z) if right else (s, 2*k*s+m*t, z)

def good(row):
    a,b,c = row
    return a>=0 and b>=0 and c>0

def fmt(row):
    return ",".join(map(str,row))

print("n","w","left","right","m","k","left_tests","right_tests",sep="\t")
for n, data in front.items():
    src = (here.parent/f"Set{n}.lean").read_text(encoding="utf-8")
    l,h = [read_rows(s) for s in src.splitlines() if s.startswith("def ")]
    assert len(l)==len(set(l)) and set(l)==set(data)
    assert len(h)==len(set(h)) and set(h)<=set(l)
    src = (here.parent/f"Hull{n}.lean").read_text(encoding="utf-8")
    witnesses = src.split("List Triple := [")[1].split("]")[0]
    edges = [tuple(map(int,re.findall(r"\d+",s))) for s in witnesses.splitlines() if s.strip()]
    assert edges==[data[p] for p in h]
    certs = []
    for s in src.split("List Cert := [")[1].split("]")[0].splitlines():
        if not s.strip(): continue
        u,v = read_rows(s)
        m,k = map(int,re.findall(r"\d+",s)[-2:])
        assert u in h and v in h and m>0 and k>0
        certs.append((u,v,m,k))
    for w in l:
        if w in h: continue
        for u,v,m,k in certs:
            left,right = tests(w,u,m,k,False),tests(w,v,m,k,True)
            if good(left) and good(right):
                print(n,fmt(w),fmt(u),fmt(v),m,k,fmt(left),fmt(right),sep="\t")
                break
        else:
            raise ValueError((n,w))
    gaps=[(a,b) for a in h for b in h if a[0]>b[0] and a[2]>b[2]]
    assert gaps==([] if n<18 else [((896,1287,505),(872,1303,503))])
