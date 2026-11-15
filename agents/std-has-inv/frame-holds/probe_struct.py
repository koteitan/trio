"""frame-holds: the frame fields on ALL structurally valid matrices below SRO up to a length (standard or not).

Enumerates by DFS every matrix N < SRO with N[0] = (0,0,0) whose structural fields (SInv, SInvX of
tmp/wf/WfInvX/audit.py: E00 Z2 R12 R01 R0P R1S RowJ SibDec Z1C BumpE2 BumpLeaf UAT UAB) hold for N and hence for
every prefix (the fields are checked on every prefix while extending). For each N with a defined evaluator:
whether it is standard (bms -s), whether the carried value fields of Inv3V3 hold (CARRY_OK), or at least
cons, rank, good (GOOD3 carry_bad), or not even these (good3_bad), and the frame fields (probe_fields.measure).

usage: nice -n 15 python3 probe_struct.py OUT.json MAXLEN NPROC
"""
import sys, os, json, collections, time
for p in ['/home/koteitan/proofs/trio/tmp/wf/WfExQ', '/home/koteitan/proofs/trio/tmp/wf/WfInvX',
          '/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/wf/WfReM',
          '/home/koteitan/proofs/trio/tmp/codex', '/home/koteitan/proofs/trio/tmp/t0/probes',
          os.path.dirname(os.path.abspath(__file__))]:
    if p not in sys.path: sys.path.append(p)
import audit as A
import probe_inv3_prefix as P
import probe_fields as F

SRO = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0)]
STRUCT = ('E00', 'Z2', 'R12', 'R01', 'R0P', 'R1S', 'RowJ', 'SibDec', 'Z1C', 'BumpE2', 'BumpLeaf', 'UAT', 'UAB')
CARRY = ('cons', 'good', 'rank', 'vs', 'fc', 'fo', 'kd', 'td', 'ph', 'fc3', 'vra', 'rootS', 'rootP')
FIELDS = ('adsx', 'aus', 'tplosx', 'leaf', 'tploq', 'auw0', 'trigs', 'tplon', 'adn0', 'leafw.lim', 'leafw.succ')

def struct_ok(M):
    ok = [True]
    def note(f, o, info):
        if not o: ok[0] = False
    A.structural(M, note)
    return ok[0]

def extensions(M):
    out = []
    last = M[-1]
    for e0 in range(0, last[0] + 2):
        for e1 in range(0, 6):
            for e2 in (0, 1):
                c = (e0, e1, e2)
                N = M + [c]
                if not N < SRO: continue
                if struct_ok(N): out.append(N)
    return out

def classify(M):
    cnt = collections.Counter(); ex = {}
    cnt['struct_ok'] += 1
    try:
        c, e = A.audit(M)
    except Exception:
        cnt['audit_exception'] += 1; return cnt, ex
    if c.get('eval_failed'): cnt['eval_failed'] += 1; return cnt, ex
    bad = [f for f in CARRY if c.get(f + '.fail', 0)]
    std = P.std(M)
    g = not any(f in bad for f in ('cons', 'good', 'rank'))
    tag = ('std ' if std else 'nonstd ') + ('CARRY_OK' if not bad else ('GOOD3 carry_bad' if g else 'good3_bad'))
    cnt[tag] += 1
    if std and bad: ex['std carry_bad'] = (len(M), F.ms(M), repr(bad))
    c2, e2 = F.measure(M)
    for k, v in c2.items():
        if '|' in k and (k.split('|')[1].startswith(('E:', 'P:', 'seed', 'Dframe', 'bad')) or k.startswith('tp1D')):
            cnt['%s %s' % (tag, k)] += v
            if 'needs more' in k or 'nonpfx' in k or 'seed<E' in k:
                ex['%s %s' % (tag, k)] = (len(M), F.ms(M), '')
    for f in ('tp1D', 'tp1S', 'leafS'):
        if c2.get(f + '.cases', 0): cnt['%s %s.cases' % (tag, f)] += c2[f + '.cases']
        if c2.get(f + '.fail', 0):
            cnt['%s %s.fail' % (tag, f)] += c2[f + '.fail']; ex['%s %s.fail' % (tag, f)] = (len(M), F.ms(M), '')
    for f in FIELDS:
        if c2.get(f + '.cases', 0):
            cnt['%s %s.mats' % (tag, f)] += 1
            cnt['%s %s.cases' % (tag, f)] += c2[f + '.cases']
        if c2.get(f + '.fail', 0):
            cnt['%s %s.fmats' % (tag, f)] += 1
            cnt['%s %s.fail' % (tag, f)] += c2[f + '.fail']
            key = '%s %s.fail' % (tag, f)
            ex[key] = (len(M), F.ms(M), e2.get(f + '.fail', ('', '', ''))[2])
    return cnt, ex

def subtree(args):
    M, maxlen = args
    cnt = collections.Counter(); ex = {}
    stack = [M]
    while stack:
        N = stack.pop()
        c, e = classify(N)
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
        cnt['len %d' % len(N)] += 1
        if len(N) < maxlen: stack.extend(extensions(N))
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    out = sys.argv[1]; maxlen = int(sys.argv[2]); npr = int(sys.argv[3])
    t0 = time.time()
    # split the search at depth 4
    front = [[(0, 0, 0)]]; cnt = collections.Counter(); ex = {}
    for _ in range(3):
        nxt = []
        for M in front:
            c, e = classify(M); cnt.update(c); cnt['len %d' % len(M)] += 1
            for k, v in e.items():
                if k not in ex or v[0] < ex[k][0]: ex[k] = v
            nxt.extend(extensions(M))
        front = nxt
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(subtree, [(M, maxlen) for M in front]):
            cnt.update(c)
            for k, v in e.items():
                if k not in ex or v[0] < ex[k][0]: ex[k] = v
    res = {'maxlen': maxlen, 'sec': round(time.time() - t0), 'cnt': dict(sorted(cnt.items())), 'ex': ex}
    json.dump(res, open(out, 'w'), indent=1)
    print('maxlen', maxlen, 'sec', res['sec'])
    for k, v in sorted(cnt.items()): print('   ', v, k)
    for k, v in sorted(ex.items()): print('   EX', k, v)
