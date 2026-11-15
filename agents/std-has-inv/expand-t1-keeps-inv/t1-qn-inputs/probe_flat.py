"""t1-qn-inputs / qn-upg-parent: a structural pattern, counted on standard matrices (no evaluation).
'flat step' at a column c with p = P_0(c):  e1(p) = e1(c), e2(p) = 0, e2(c) = 0, and c has a child with row 1 = e1(c) + 1.
Also counted: the same with e2(p) = 1 ('bump parent'), and the columns with a child of row 1 = e1 + 1 in all.
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_flat.py"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B = F.B; A = B.A
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def par0(M, i):
    for j in range(i - 1, -1, -1):
        if M[j][0] < M[i][0]: return j
    return None
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    cnt['matrices'] += 1
    P = [par0(M, i) for i in range(len(M))]
    up = set()
    for d in range(len(M)):
        c = P[d]
        if c is not None and M[d][1] == M[c][1] + 1: up.add(c)
    for c in up:
        cnt['columns with a child of row 1 = e1 + 1'] += 1
        p = P[c]
        if p is None or M[p][1] != M[c][1]: continue
        k = 'same row 1 as the parent: e2(p)=%d, e2(c)=%d' % (M[p][2], M[c][2])
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), (p, c))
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
