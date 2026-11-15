"""Check a matrix M that fails T2VRAQNDom: standardness, the fields of the invariant at M, and VSmallRAll at M[2], M[3].
usage: python3 cex_check.py '(0,0,0)...'"""
import sys, os, re, subprocess, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qn6, qn7
from qn6 import *
from qnshow import show, parse
import trio
import probe_inv3_prefix as PI
BMS = os.path.expanduser('~/code/yaBMS/c/bms')
def std(M):
    r_ = subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True)
    return r_.stdout.strip() == '1'
def fields(M):
    C = Ctx(M); cnt = collections.Counter(); bad = {}
    if not C.ok: return 'EVAL FAIL', {}
    def note(f, ok, info=None):
        if ok is None: return
        cnt[(f, bool(ok))] += 1
        if not ok: bad.setdefault(f, info)
    PI.inv_fields(C, note)
    return {f: (cnt[(f, True)], cnt[(f, False)]) for f in PI.FIELDS}, bad
for s in sys.argv[1:]:
    M = parse(s)
    print('M standard:', std(M), ' below SRO:', M < SRO, ' length', len(M))
    show(M)
    c, e = qn6.measure(M)
    print('qn6:', dict(c))
    print('fields of the invariant at M (ok, fail):', fields(M))
    c7, e7 = qn7.measure(M)
    print('qn7 at M:', dict(c7), e7)
    for j in range(len(M) - 1, 1, -1):
        P = M[:j]
        f, bad = fields(P)
        c7, e7 = qn7.measure(P)
        fl = {k: v for k, v in f.items() if v[1]} if isinstance(f, dict) else f
        if fl or any('FAIL' in k and k.startswith('TR') for k in c7): print('  prefix', j, 'failing fields:', fl, {k: v for k, v in c7.items() if 'FAIL' in k})
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        print('N = M[%d]: standard %s, length %d' % (n, std(N), len(N)))
        f, bad = fields(N)
        print('  fields (ok, fail):', f)
        print('  first failures:', {k: str(v)[:200] for k, v in bad.items()})
        c7, e7 = qn7.measure(N)
        print('  qn7 (VSmallRAll = TR):', dict(c7))
        for k, v in e7.items(): print('   EX', k, v)
