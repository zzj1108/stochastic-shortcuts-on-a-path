"""Exact first breakpoint on paths. Python 3.9+, NumPy. Stations are 1-based in CSV."""
import argparse
import csv
from fractions import Fraction
from itertools import combinations
import sys
import numpy as np


def one_gain(n, a, b):
    k = b - a
    l, r, m = a, n - 1 - b, k // 2
    v = m*(m+1)*(m+2)//3 if k % 2 else m*(m+1)*(2*m+1)//6
    return (k-1)*l*r + (l+r)*(k*k//4) + v


def insert(d, a, b):
    via = d[:, a, None] + 1 + d[b, None, :]
    return np.minimum(d, np.minimum(via, via.T))


def enumerate_path(n):
    sites = np.arange(n, dtype=np.int64)
    path = np.abs(sites[:, None] - sites)
    base = n*(n*n-1)//6
    edges = sorted(((a, b) for a, b in combinations(range(n), 2) if b-a>1),
                   key=lambda e: -one_gain(n, *e))
    gains = [one_gain(n, *e) for e in edges]
    s0 = gains[0]+gains[1]
    t0, initial = -1, None
    for i, e in enumerate(edges[:-1]):
        if gains[i]+gains[i+1] < s0:
            break
        d = insert(path, *e)
        for j in range(i+1, len(edges)):
            if gains[i]+gains[j] < s0:
                break
            t = base - int(insert(d, *edges[j]).sum())//2
            if t>t0:
                t0, initial = t, (e, edges[j])
    top = Fraction(1)
    next_pair = None
    for i, e in enumerate(edges[:-1]):
        d = insert(path, *e)
        assert base - int(d.sum())//2 == gains[i]
        for j in range(i+1, len(edges)):
            s = gains[i]+gains[j]
            loss = s0-s
            if not loss:
                continue
            # T <= base; for this i, loss is nondecreasing in j.
            if loss*top.denominator >= (loss+base-t0)*top.numerator:
                break
            t = base - int(insert(d, *edges[j]).sum())//2
            if t>t0 and loss*top.denominator < (loss+t-t0)*top.numerator:
                top = Fraction(loss, loss+t-t0)
                next_pair = s, t, (e, edges[j])
    def label(pair):
        return '+'.join(f'{a+1}-{b+1}' for a,b in pair)
    if next_pair is None:
        return [n, s0, t0, label(initial), '', '', '', '', '']
    s, t, pair = next_pair
    return [n, s0, t0, label(initial), s, t, label(pair), top.numerator, top.denominator]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int, nargs='?', default=4)
    parser.add_argument('end', type=int, nargs='?', default=32)
    args = parser.parse_args()
    if not 4 <= args.start <= args.end <= 1000:
        parser.error('supply 4 <= start <= end <= 1000; large instances can be slow')
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['n','S0','T0','initial','S1','T1','challenger','numerator','denominator'])
    for n in range(args.start,args.end+1):
        writer.writerow(enumerate_path(n))
        sys.stdout.flush()
