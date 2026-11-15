"""More residuals of the tree on the grafted standard matrices of graft3_matrices.txt, with existing probes of tmp/claude:
measure_vdu (VDomU), measure_esc2 (T2VRACopyEsc2, VDK), measure_unc (QNRelR.unc), measure_strict (the k-free seed fields),
measure_sibv (siblings with the same column), measure_canon86 (HCanon), measure_noswitch4b (QRNoSwitch classes),
and tools/probe_t2vrak (T2VRAK KAG).  Their docstrings define the counters; a module that raises is reported.
usage: python3 graft_other2.py graft3_matrices.txt MODULE..."""
import sys, os, collections, importlib
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
MODS = sys.argv[2:]
mods = {}
for name in MODS:
    try: mods[name] = importlib.import_module(name)
    except Exception as e: print('import failed:', name, type(e).__name__, str(e)[:100])
from qnshow import parse
def work(line):
    M = parse(line.strip()); cnt = collections.Counter()
    for name, mod in mods.items():
        try:
            res = mod.measure(M)
            c = res[0] if isinstance(res, tuple) else res
        except Exception as ex_:
            cnt['%s: exception %s' % (name, type(ex_).__name__)] += 1; continue
        for k, v in c.items():
            if isinstance(v, (int, float)): cnt['%s: %s' % (name, k)] += v
    return cnt
if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    tot = collections.Counter()
    with Pool(2) as pool:
        for c in pool.imap_unordered(work, lines, chunksize=25): tot.update(c)
    for k, v in sorted(tot.items(), key=lambda t: str(t[0])): print(v, k)
