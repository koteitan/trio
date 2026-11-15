"""t1-qn-inputs / qn-upg-parent / keep-upg: which hypotheses of KeepUpg are needed, and the converse.
For every standard matrix below SRO, every column i and every counted child c of i (B = the state before c,
o(c) = psi_s(y), (hi, lo) = split y at Omega_{s+1}):
  frames with v(c) = v(i) are counted under the key
     (y = 0 or not;  B < y or not;  lo = 0 or not;  first / later counted child;  upg(c) = i / another column / none)
  frames with upg(c) = i are counted under  'upg(c)=i: keep' / 'upg(c)=i: not keep (...)'.
KeepUpg is the statement: v(c) = v(i), y != 0, B < y, lo = 0  ==>  upg(c) = i.
usage: CAP=6000 NP=2 [SETS=a,b] python3 probe_fcu2.py   (CAP=0: whole sets)"""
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
            u = C.upg(c)
            s, y, _ = C.o(c)
            if s != vi and u != i: continue
            Bst = spa(vi, sumN([C.o(d) for d in cl[:idx]]))
            hi, lo = split(y, (succ(s), Z, Z))
            desc = '%s, %s, %s, %s counted' % ('y=0' if y == Z else 'y!=0', 'B<y' if lt(Bst, y) else 'B>=y',
                                                 'lo=0' if lo == Z else 'lo!=0', 'first' if idx == 0 else 'later')
            if s == vi:
                note('v(c)=v(i): %s, upg(c) %s' % (desc, '= i' if u == i else 'none' if u is None else 'another column'), (i, c))
            if u == i:
                keep = s == vi and y != Z and lt(Bst, y) and lo == Z
                note('upg(c)=i: ' + ('keep' if keep else 'not keep (%s%s)' % ('' if s == vi else 'v(c)!=v(i), ', desc)), (i, c))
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
