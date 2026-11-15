"""The second generation of the grafts of agent QN (../../t2-seed-frames/qn-dom-f/graft5.py), saved as a list:
the standard candidates M1 = A[n][:k] ++ [bump(q)] built from prefixes A of the expansions M[2] of the matrices of
graft3_matrices.txt.  Output: one matrix per line.
Usage: NB=300 nice -n 15 python3 gen2.py OUT.txt"""
import sys, os
QD = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
sys.path.insert(0, QD)
import graft5 as G5
from graft5 import *
if __name__ == '__main__':
    NB = int(os.environ.get('NB', '300'))
    src = QD + '/graft3_matrices.txt'
    lines = [l for l in open(src).read().split('\n') if l.strip()]
    lines.sort(key=len)
    bases = {}
    for l in lines:
        M = parse(l)
        N2 = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]
        for k in range(len(M) + 1, min(len(N2), 26) + 1):
            A = N2[:k]; key = mstr(A)
            if key in bases: continue
            b = bases_of(A)
            if b: bases[key] = (A, b)
        if len(bases) >= NB: break
    bl = sorted(bases.values(), key=lambda t: len(t[0]))[:NB]
    seen = set(open(src).read().split('\n'))
    keys = []
    for a in bl:
        for key in G5.cands(a):
            if key not in seen: seen.add(key); keys.append(key)
    out = [k for k in keys if std(parse(k))]
    open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
    print('bases', len(bl), 'candidates', len(keys), 'standard', len(out))
