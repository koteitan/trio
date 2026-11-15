"""frame-holds: do the frame fields follow from the invariants of N itself?

Test on NON-standard matrices N below SRO that satisfy every structural field (SInv, SInvX) and every carried value
field of Inv3V3 (cons good rank vs fc fo kd td ph fc3 vra rootS rootP; checker tmp/wf/WfInvX/audit.py).
If a frame field fails on such an N, it does not follow from these fields of N: its proof needs that N is standard.

Candidates: mutations of standard matrices (one entry +-1, one column deleted, one column duplicated, one column
inserted that is a copy of another column with row 0 adjusted), kept if below SRO, not standard (bms -s), evaluator
defined, and all the fields above hold.

usage: nice -n 15 python3 probe_nonstd.py OUT.json CAP MAXLEN NPROC SETFILE...
  env T1ONLY=1: only seeds whose last column has type t = 1.
  env BADONLY=1: only seeds on which AbsDS (without the bad-shape disjunct) fails.
  env LEAFONLY=1: only seeds with a limit leaf pair of TP1LeafG.
  env AUSONLY=1: only seeds with an instance of AbsUS that does not hold at the index E (it needs the seed).
  env DUMPOK=path: append the non-standard matrices with every carried field to path.<pid> (for a second
  generation of mutations; a SETFILE ending in .txt is read as one matrix per line).
Tags: CARRY_OK (every carried field holds), GOOD3 carry_bad (cons, rank, good hold, another carried field
fails), good3_bad.
"""
import sys, os, json, collections, random, time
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
LIVE = ('adsx', 'aus', 'tplosx', 'leaf')
DEAD = ('tploq', 'auw0', 'trigs', 'tplon', 'adn0', 'leafw.lim', 'leafw.succ')

def mutations(M):
    n = len(M); out = set()
    for j in range(1, n):
        for r in range(3):
            for d in (-1, 1):
                c = list(M[j]); c[r] += d
                if c[r] < 0: continue
                out.add(tuple(M[:j] + [tuple(c)] + M[j + 1:]))
        out.add(tuple(M[:j] + M[j + 1:]))
        out.add(tuple(M[:j] + [M[j]] + M[j:]))
        for i in range(1, n):
            c = (M[j - 1][0] + 1, M[i][1], M[i][2])
            out.add(tuple(M[:j] + [c] + M[j:]))
    c0 = M[-1]
    for i in range(1, n):
        for e0 in range(1, c0[0] + 2):
            out.add(tuple(M + [(e0, M[i][1], M[i][2])]))
    return out

def measure(M):
    M = [tuple(c) for c in M]
    cnt = collections.Counter(); ex = {}
    cnt['cand'] += 1
    if not M < SRO or M[0] != (0, 0, 0): return cnt, ex
    cnt['below_SRO'] += 1
    try:
        c, e = A.audit(M)
    except Exception as err:
        cnt['audit_exception'] += 1; return cnt, ex
    if c.get('eval_failed'): cnt['eval_failed'] += 1; return cnt, ex
    if any(c.get(f + '.fail', 0) for f in STRUCT): cnt['struct_fail'] += 1; return cnt, ex
    cnt['struct_ok'] += 1
    bad = [f for f in CARRY if c.get(f + '.fail', 0)]
    if P.std(M): cnt['standard'] += 1; return cnt, ex
    cnt['nonstd struct_ok'] += 1
    for f in bad: cnt['nonstd carry fail: ' + f] += 1
    c2, e2 = F.measure(M)
    g = not any(f in bad for f in ('cons', 'good', 'rank'))
    tag = 'CARRY_OK' if not bad else ('GOOD3 carry_bad' if g else 'good3_bad')
    cnt['nonstd ' + tag] += 1
    if not bad and os.environ.get('DUMPOK'):     # keep the non-standard matrices with every carried field
        with open('%s.%d' % (os.environ['DUMPOK'], os.getpid()), 'a') as fo: fo.write(F.ms(M) + '\n')
    for k, v in c2.items():
        if '|' in k and (k.split('|')[1].startswith(('E:', 'P:', 'seed', 'Dframe', 'bad')) or k.startswith('tp1D')):
            cnt['%s %s' % (tag, k)] += v
            if 'needs more' in k or 'nonpfx' in k or 'seed<E' in k:
                ex['%s %s' % (tag, k)] = (len(M), F.ms(M), '')
    for f in ('tp1D', 'tp1S', 'leafS'):
        if c2.get(f + '.cases', 0): cnt['%s %s.cases' % (tag, f)] += c2[f + '.cases']
        if c2.get(f + '.fail', 0):
            cnt['%s %s.fail' % (tag, f)] += c2[f + '.fail']; ex['%s %s.fail' % (tag, f)] = (len(M), F.ms(M), '')
    for f in LIVE + DEAD:
        if c2.get(f + '.cases', 0):
            cnt['%s %s.mats' % (tag, f)] += 1
            cnt['%s %s.cases' % (tag, f)] += c2[f + '.cases']
        if c2.get(f + '.fail', 0):
            cnt['%s %s.fmats' % (tag, f)] += 1
            cnt['%s %s.fail' % (tag, f)] += c2[f + '.fail']
            key = '%s %s.fail' % (tag, f)
            ex[key] = (len(M), F.ms(M), e2.get(f + '.fail', ('', '', ''))[2])
    return cnt, ex

def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        c, e = measure(M)
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    out = sys.argv[1]; cap = int(sys.argv[2]); maxlen = int(sys.argv[3]); npr = int(sys.argv[4])
    res = {}
    if os.path.exists(out): res = json.load(open(out))
    for f in sys.argv[5:]:
        name = os.path.basename(f)
        key = '%s@%d,len<=%d' % (name, cap, maxlen)
        if key in res: continue
        t0 = time.time()
        if f.endswith('.txt'):                  # one matrix per line, as (a,b,c)(a,b,c)...
            import re
            raw = [[tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', l)] for l in open(f) if l.strip()]
        else:
            raw = A.load(f)
        mats = [[tuple(c) for c in m] for m in raw if 2 <= len(m) <= maxlen]
        if os.environ.get('T1ONLY'): mats = [m for m in mats if m[-1][1] != 0 and m[-1][2] == 0]
        if os.environ.get('LEAFONLY'):  # only seeds with a limit leaf pair of TP1LeafG
            mats = [m for m in mats if F.measure(m)[0].get('leaf.cases', 0)]
        if os.environ.get('AUSONLY'):   # only seeds with an instance of AbsUS that needs more than E
            mats = [m for m in mats if F.measure(m)[0].get('aus|E:needs more than E', 0)]
        if os.environ.get('BADONLY'):   # only seeds where the form without the bad-shape disjunct fails
            mats = [m for m in mats if F.measure(m)[0].get('ads.old.fail', 0)]
        random.seed(11)
        if cap and len(mats) > 20 * cap and os.environ.get('AUSONLY'): mats = random.sample(mats, 20 * cap)
        if cap and len(mats) > cap and not (os.environ.get('LEAFONLY') or os.environ.get('AUSONLY')): mats = random.sample(mats, cap)
        if cap and len(mats) > cap: mats = random.sample(mats, cap)
        cands = set()
        for m in mats: cands |= mutations(m)
        cands = [list(c) for c in cands]
        cnt = collections.Counter(); ex = {}
        with Pool(npr) as pool:
            for c, e in pool.imap_unordered(work, (cands[i:i + 50] for i in range(0, len(cands), 50))):
                cnt.update(c)
                for k, v in e.items():
                    if k not in ex or v[0] < ex[k][0]: ex[k] = v
        res[key] = {'set': f, 'seeds': len(mats), 'cands': len(cands), 'sec': round(time.time() - t0),
                    'cnt': dict(sorted(cnt.items())), 'ex': ex}
        json.dump(res, open(out, 'w'), indent=1)
        print(key, 'seeds', len(mats), 'cands', len(cands), 'sec', round(time.time() - t0), flush=True)
        for k, v in sorted(cnt.items()): print('   ', v, k)
        for k, v in sorted(ex.items()): print('   EX', k, v)
