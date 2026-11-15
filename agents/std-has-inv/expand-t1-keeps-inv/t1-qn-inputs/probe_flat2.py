"""t1-qn-inputs / qn-upg-parent: structural patterns around a column whose row 1 rises at a child (no evaluation).
For every standard matrix below SRO and every column c with row 2 zero, a row-0 parent p with e1(p) >= e1(c),
and a child d with e1(d) = e1(c) + 1, the case is counted under the key
  (e1(p) = e1(c) or >,  e2(p),  c is the first child of p or a later one,  upg(c): none / parent / ancestor / next).
Also counted: a column (.,b,0) with a child (.,b,1) ('child with row 2 one under a row-2-zero parent of the same row 1').
upg is the function of Eval.lean, written out here.
usage: CAP=0 NP=2 [SETS=a,b] python3 probe_flat2.py"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def pars(M):
    n = len(M); P0 = [None] * n; P1 = [None] * n
    for i in range(n):
        for j in range(i - 1, -1, -1):
            if M[j][0] < M[i][0]: P0[i] = j; break
        q = P0[i]
        while q is not None and not M[q][1] < M[i][1]: q = P0[q]
        P1[i] = q
    return P0, P1
def upg(M, P0, P1, n):
    if M[n][1] == 0 or M[n][2] == 1 or n + 1 == len(M): return None
    m = P1[n]
    if m is None: return None
    L = (M[m][0] + 1, M[n][1], M[m][2] + 1)
    if P1[n + 1] == m and M[n + 1] == L: return n + 1
    q = P0[n]
    while q is not None:
        if P1[q] == m and M[q] == L and M[q][0] < M[n + 1][0]: return q
        q = P0[q]
    return None
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    cnt['matrices'] += 1
    P0, P1 = pars(M)
    def note(k, info):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
    up = set()
    for d in range(len(M)):
        c = P0[d]
        if c is None: continue
        if M[d][1] == M[c][1] + 1: up.add(c)
        if M[c][2] == 0 and M[d][2] == 1 and M[d][1] == M[c][1]: note('row-2-one child of a row-2-zero parent, same row 1', (c, d))
    for c in up:
        p = P0[c]
        if p is None or M[c][2] != 0 or M[p][1] < M[c][1]: continue
        u = upg(M, P0, P1, c)
        uk = 'none' if u is None else 'parent' if u == p else 'next' if u == c + 1 else 'ancestor'
        note('e1(p)%se1(c), e2(p)=%d, %s child, upg(c): %s' % ('=' if M[p][1] == M[c][1] else '>', M[p][2],
             'first' if c == p + 1 else 'later', uk), (p, c))
    return cnt, ex
def work(ms):
    cnt = collections.Counter(); ex = {}
    for M in ms:
        c, e = one(M)
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '6000')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open(ROOT + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    BIG = ('std_b', 'expPt2', 'ext2n2', 'ext2.pkl', 't2ext', 'graftA3', 'graftQ3')
    if os.environ.get('SETS'): sets = [s for s in sets if any(t in s for t in os.environ['SETS'].split(','))]
    else: sets = [s for s in sets if not any(t in s for t in BIG)]
    tot = collections.Counter(); exs = {}; nm = 0
    for f in sets:
        ms = A.load(f)
        if CAP: ms = ms[:CAP]
        nm += len(ms)
        with Pool(NP) as pool:
            for c, e in pool.imap_unordered(work, [ms[j:j + 500] for j in range(0, len(ms), 500)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest examples')
    for k in sorted(exs): print(k, exs[k])
