"""t1-qn-inputs / qn-upg-parent: is QnUpgR an instance of a statement about every frame?
For every standard matrix below SRO (not only sources), every column i and every counted child c of i, with
B = the state before c, o(c) = psi_s(y), (hi, lo) = split y at Omega_{s+1}:
  'keep'   : the frame rewrites (B < y and Omega_{v(i)} < o(c)), lo = 0 and s = v(i)      (the new state is y, same subscript)
  'equal'  : o(i) = o(c)
Counted by: c is the first counted child or a later one; c upgrades to i or not; and, for 'keep', whether c is the
last counted child (then o(i) = o(c)).
The candidate statement FCU: keep  ==>  c is the first counted child and upg(c) = i.
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_fcu.py   (CAP=0: whole sets)"""
import sys, json, collections, os
ROOT = '/home/koteitan/proofs/trio'
sys.path.insert(0, ROOT + '/tmp/codex')
import inv3v3_frame_qn_audit_20261101 as F
B_ = F.B; A = B_.A
Z = A.Z; lt = A.lt; split = A.split; succ = A.succ; spa = A.spa; sumN = A.sumN
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def one(M):
    M = list(map(tuple, M)); cnt = collections.Counter(); ex = {}
    def note(k, info=None):
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), repr(info)[:200])
    if len(M) < 2 or not M < B_.SRO: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    cnt['matrices'] += 1
    for i in range(len(M)):
        cl = C.CL(i); vi = C.v(i)
        for idx, c in enumerate(cl):
            cnt['frames'] += 1
            pos = 'first counted' if idx == 0 else 'later counted'
            up = 'upg(c)=i' if C.upg(c) == i else 'upg(c)!=i'
            if C.o(i) == C.o(c): note('equal: %s, %s' % (pos, up), (i, c))
            s, y, _ = C.o(c)
            Bst = spa(vi, sumN([C.o(d) for d in cl[:idx]]))
            if not (lt(Bst, y) and lt((vi, Z, Z), (s, y, Z))): continue
            hi, lo = split(y, (succ(s), Z, Z))
            if lo != Z or s != vi: continue
            note('keep: %s, %s, %s' % (pos, up, 'last counted' if idx == len(cl) - 1 else 'not last counted'), (i, c))
    return cnt, ex
def work(ms):
    cnt = collections.Counter(); ex = {}
    for M in ms:
        try: c, e = one(M)
        except Exception as err:
            c = collections.Counter({'exception.FAIL': 1}); e = {'exception': (len(M), mstr(M), repr(err))}
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '6000')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open(ROOT + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    BIG = ('std_b', 'expPt2', 'ext2n2', 'ext2.pkl', 't2ext', 'graftA3', 'graftQ3')
    if os.environ.get('SETS') == 'BIG': sets = [s for s in sets if any(t in s for t in BIG)]
    elif os.environ.get('SETS'): sets = [s for s in sets if any(t in s for t in os.environ['SETS'].split(','))]
    else: sets = [s for s in sets if not any(t in s for t in BIG)]
    tot = collections.Counter(); exs = {}; nm = 0
    for f in sets:
        ms = A.load(f)
        if CAP: ms = ms[:CAP]
        nm += len(ms)
        with Pool(NP, maxtasksperchild=200) as pool:
            for c, e in pool.imap_unordered(work, [ms[j:j + 50] for j in range(0, len(ms), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('=== totals over %d sets, %d matrices (CAP=%d)' % (len(sets), nm, CAP))
    for k in sorted(tot): print(k, tot[k])
    print('=== smallest examples')
    for k in sorted(exs): print(k, exs[k])
