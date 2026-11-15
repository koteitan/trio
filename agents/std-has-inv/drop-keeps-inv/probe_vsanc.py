"""drop-keeps-inv/hard-gap: statements about M alone on the components of a subscript at the level of an ancestor.
For a column c (row 1 nonzero) and an ancestor frame (i, cs): cs is a counted child of i and cs = c or cs is a row-0
ancestor of c;  a = v(i), B = the state of the frame of i before cs.
 small(i, cs, c):  every d in comps a (v c) is <= Om(v c) or <= B.
Variants (the premise on the path from i down to c):
 A    no premise                         D1   cs = P_0(c) (c a child of cs), no premise
 T    the frame (i, cs) rewrites         D1T  cs = P_0(c) and (i, cs) rewrites
 P    (i, cs) rewrites and every frame from cs down to P_0(c) rewrites at its child on the path (the levels of
      PathLvAll), each child on the path counted
cs = c is VSmallF (only counted as a check).
The variants with '<' add the premise v(i) < v(cs).
Rewrites: the child value psi s y has B_frame < y and Om(v frame) < psi s y."""
import sys, json, collections, os, random
R = '/home/koteitan/proofs/trio'
for p in [R + '/tools', R + '/tmp/wf/WfDrE', R + '/tmp/wf/WfInvD', R + '/tmp/wf/WfReM', R + '/tmp/codex']:
    sys.path.insert(0, p)
import probe_dropres as D
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, spa, sumN
from lhd_exact import comps
import ytosk_eval as Y
import invd, pv2
SRO = invd.SRO; ms = invd.ms; Om = D.Om
def probe(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SRO or len(M) < 2: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    n = len(M)
    def X(tag, info=''):
        cnt[tag] += 1
        if tag not in ex or len(M) < ex[tag][0]: ex[tag] = (len(M), ms(M), str(info)[:300])
    CLs = {}
    def CL(i):
        if i not in CLs: CLs[i] = C.CL(i)
        return CLs[i]
    def frame(i, cs):
        """(counted, B, rewrites) of the child cs at i"""
        cl = CL(i)
        if cs not in cl: return None
        k = cl.index(cs)
        B = spa(C.v(i), sumN([C.o(d) for d in cl[:k]]))
        o = C.o(cs)
        rw = bool(o) and o[2] == Z and lt(B, o[1]) and lt(Om(C.v(i)), o)
        return B, rw
    for c in range(1, n):
        if M[c][1] == 0: continue
        vc = C.v(c)
        # walk up
        cs = c; i = C.e.par(0, c); allrw = True; depth = 0
        while i is not None:
            fr = frame(i, cs)
            if fr is None: break                      # the path child is not counted: stop
            B, rw = fr
            ok = all(le(d, Om(vc)) or le(d, B) for d in comps(C.v(i), vc))
            def note(k):
                cnt[k + '.cases'] += 1
                if not ok: X(k + '.FAIL', (i, cs, c))
            lo = lt(C.v(i), C.v(cs))                  # v(i) < v(cs)
            if depth == 0: note('VSmallF')
            else:
                note('A')
                if rw: note('T')
                if depth == 1:
                    note('D1')
                    if rw: note('D1T')
                if allrw and rw: note('P')
                if lo:
                    note('A<')
                    if rw: note('T<')
                    if depth == 1:
                        note('D1<')
                        if rw: note('D1T<')
                    if allrw and rw: note('P<')
            allrw = allrw and rw
            cs = i; i = C.e.par(0, i); depth += 1
    return cnt, ex
def work(b):
    cnt = collections.Counter(); ex = {}
    for M in b:
        try: c, e = probe(M)
        except Exception as er:
            c = collections.Counter({'exc.' + type(er).__name__: 1}); e = {'exc': (len(M), ms(M), repr(er)[:200])}
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '1'))
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names == ['ALLSMALL']: sel = [f for f in sets if os.path.getsize(f) < 100e6]
    else: sel = [f for f in sets if f.split('/')[-1][:-4] in names]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sel:
            data = pv2.load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('SET', f.split('/')[-1], json.dumps(dict(sorted(tot.items()))), flush=True)
    for k, v in sorted(tot.items()): print('%10d %s' % (v, k))
    for k, v in sorted(exs.items()): print('EX', k, v)
