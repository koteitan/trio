"""Other residuals of the tree on the grafted standard matrices of graft3_matrices.txt, with the existing probes
tmp/claude/measure_rest86.py (TP1 leaf conditions, T2VRAQNDom, T2VRASeedC, T2C2QKids) and tmp/claude/measure_hn86.py
(T2VRAPre, T2VRACopyEsc, T2VRASeed, FDshAt, VDK).  Their docstrings define the counters.
usage: python3 graft_other.py graft3_matrices.txt"""
import sys, os, collections, json
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/claude')
import measure_rest86 as R
import measure_hn86 as Hn
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qnshow import parse
from multiprocessing import Pool
def work(line):
    M = parse(line.strip()); cnt = collections.Counter()
    for name, mod in (('rest86', R), ('hn86', Hn)):
        try:
            c, e = mod.measure(M)
        except Exception as ex_:
            cnt['%s: exception %s' % (name, type(ex_).__name__)] += 1; continue
        for k, v in c.items(): cnt['%s: %s' % (name, k)] += v
    return cnt
if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]).read().split('\n') if l.strip()]
    tot = collections.Counter()
    with Pool(2) as pool:
        for c in pool.imap_unordered(work, lines, chunksize=25): tot.update(c)
    for k, v in sorted(tot.items()): print(v, k)
