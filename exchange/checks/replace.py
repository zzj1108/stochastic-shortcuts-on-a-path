"""Give a per-state replacement certificate. Use zero-based path coordinates."""
from collections import deque
from itertools import combinations
from functools import lru_cache
import argparse


def edges(n):
    return [(i, j) for i in range(n) for j in range(i+2, n)]


@lru_cache(maxsize=4096)
def distances(n, es):
    g = [[] for _ in range(n)]
    for i, j in [(a, a+1) for a in range(n-1)]+list(es):
        g[i].append(j)
        g[j].append(i)
    rows, total = [], 0
    for a in range(n):
        row = [-1]*n
        row[a] = 0
        queue = deque([a])
        while queue:
            i = queue.popleft()
            for j in g[i]:
                if row[j] == -1:
                    row[j] = row[i]+1
                    queue.append(j)
        rows.append(row)
        total += sum(row[a+1:])
    return rows, total


def measure(n, es, e):
    rows, old = distances(n, es)
    d = rows[e[0]][e[1]]
    new = distances(n, tuple(sorted(es+(e,))))[1]
    return d, old-new


def intact(n, es, k):
    s = (n-1)//k
    if len(es) >= k or s < 2:
        raise ValueError("Need fewer than k background edges and at least 2k+1 vertices.")
    rows = distances(n, es)[0]
    return [i*s for i in range(k) if rows[i*s][(i+1)*s] == s]


def trial(n):
    s = (n-1)//3
    t = (n+4)//10
    l = s//2-t
    r = s-2*t-l
    return s, t, l, r, t*(t+1)*(2*t+1)//6+(l+r)*t*t+l*r*(2*t-1)


def certificate(n, e, es):
    if n < 7 or len(es) != 2 or len(set(es+(e,))) != 3:
        raise ValueError("Give three distinct shortcuts on a path of order at least seven.")
    if not all(0 <= a < b-1 < n-1 for a,b in es+(e,)):
        raise ValueError("Order each edge from left to right, with span at least two.")
    s, t, l, r, floor = trial(n)
    off = intact(n, es, 3)[0]
    f = (off+l, off+l+2*t)
    print("n =", n, " tested =", e, " background =", es)
    print("isometric block =", (off,off+s), " replacement =", f, " floor =", floor)
    print("active background | old marginal | new marginal | improvement")
    improvements = []
    for size in range(3):
        for fs in combinations(es, size):
            _, old = measure(n, fs, e)
            _, new = measure(n, fs, f)
            improvements.append(new-old)
            print(fs, old, new, new-old, sep=" | ")
    print("Strict in all four active states:", min(improvements) > 0)
    return improvements


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("endpoints", type=int, nargs=6,
                        help="first the tested pair, then both background pairs")
    args = parser.parse_args()
    a,b,c,d,e,f = args.endpoints
    certificate(args.n, (a,b), ((c,d),(e,f)))
