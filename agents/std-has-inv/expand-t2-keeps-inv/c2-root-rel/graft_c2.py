"""Grafted C2 matrices (the method of ../t2-seed-frames/qn-dom-f/graft3.py, which found the counterexamples of the
case qn, applied to the case C2).

Base: a C2 matrix M without its last column, A = M[:x].  Its last column z = x - 1 has row 2 equal to 0 and row 1
nonzero (it upgrades), so A expands with t = 1 and the bad root m = P_1(z) is a proper ancestor of r.  N = A[n]
(n = 2, 3) contains, inside the block of q, ascended copies of [m, ..., r, the children of r, q, ...].
Candidates: N[:k] ++ [bump(q)] and N[:k] ++ [(d, e, 0), bump(q)] for every k from len(A) - 1 to len(N) (the
extra column is a candidate for an upgrading x - 1).  A candidate is kept if it is below SRO, standard (yaBMS
`bms -s`) and a C2 matrix (probe_c2res.c2).
usage: nice -n 15 python3 graft_c2.py <cap> <maxlen> <out.json> <in.json> [<in.json> ...]
  cap: number of bases (shortest first), maxlen: longest candidate kept."""
import sys, os, json, subprocess, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_c2res as PR
from probe_c2res import trio
BMS = os.path.expanduser('~/code/yaBMS/c/bms')


def isstd(M):
    r = subprocess.run([BMS, '-s', PR.mstr(M)], capture_output=True, text=True)
    return r.stdout.strip() == '1'


def work(M):
    cnt = collections.Counter(); out = []
    fr = PR.c2(M)
    if fr is None: return cnt, out
    C, r, q, Lc0, c0 = fr
    x = len(M) - 1; A = M[:x]; xc = M[x]
    if A[-1][2] != 0 or A[-1][1] == 0: cnt['base: last column not of type t = 1'] += 1; return cnt, out
    cnt['bases'] += 1
    for n in (2, 3):
        try:
            N = [tuple(c) for c in trio.expand([list(c) for c in A], n)]
        except Exception:
            cnt['expand failed'] += 1; continue
        for k in range(len(A) - 1, len(N) + 1):
            # the columns put between the cut and x: none, or one column with row 2 equal to 0 (a candidate for an
            # upgrading x - 1)
            mids = [[]]
            if k >= 1:
                for d in range(xc[0], N[k - 1][0] + 2):
                    for e1 in range(1, max(c[1] for c in A) + 1):
                        mids.append([(d, e1, 0)])
            for mid in mids:
                M1 = N[:k] + mid + [xc]
                if len(M1) > MAXLEN: cnt['too long'] += 1; continue
                if tuple(M1) == tuple(M): continue
                if not M1 < PR.SRO: cnt['not below SRO'] += 1; continue
                if not isstd(M1): cnt['not standard'] += 1; continue
                cnt['standard'] += 1
                try:
                    ok = PR.c2(M1) is not None
                except Exception:
                    ok = False; cnt['exception in c2'] += 1
                if ok: cnt['standard, C2 (%d columns between)' % len(mid)] += 1; out.append(M1)
                else: cnt['standard, not C2'] += 1
    return cnt, out


MAXLEN = 60
if __name__ == '__main__':
    from multiprocessing import Pool
    cap = int(sys.argv[1]); MAXLEN = int(sys.argv[2]); outf = sys.argv[3]
    rows = []; seen = set()
    for f in sys.argv[4:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            m = [tuple(c) for c in m]
            if tuple(m) not in seen: seen.add(tuple(m)); rows.append(m)
    rows.sort(key=len); rows = rows[:cap]
    tot = collections.Counter(); res = []; got = set(seen)
    with Pool(2, initializer=lambda: globals().__setitem__('MAXLEN', MAXLEN)) as pool:
        for cnt, out in pool.imap_unordered(work, rows, chunksize=5):
            tot.update(cnt)
            for M1 in out:
                if tuple(M1) not in got: got.add(tuple(M1)); res.append(M1)
    res.sort(key=len)
    json.dump([[list(c) for c in M1] for M1 in res], open(outf, 'w'))
    for k, v in sorted(tot.items()): print(v, k)
    print(len(res), 'new C2 matrices; lengths', (len(res[0]), len(res[-1])) if res else None)
