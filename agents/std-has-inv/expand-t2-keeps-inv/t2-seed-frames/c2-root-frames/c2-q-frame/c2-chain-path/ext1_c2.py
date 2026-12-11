"""c2-chain-path (2026-12-11): case C2 by one more column.  For each standard P of a set and each column (a, b, 1)
(1 <= a <= e0(last) + 1, 1 <= b <= max row 1 + 1), M = P + [(a, b, 1)] is classified by probe_c2jump.analyze
(structure only).  The candidates of case C2 with an untopped c0 are then checked for standardness with the yaBMS
binary (bms -s), JUMP candidates first.  Writes the standard C2 matrices found to OUT.json.
usage: [BMS=path/to/bms] nice -n 15 python3 ext1_c2.py SET.pkl NPROC OUT.json"""
import sys, os, pickle, json, collections, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_c2jump import analyze, S
from multiprocessing import Pool
BMS = os.environ.get('BMS', os.path.expanduser('~/code/yaBMS/c/bms'))


def cands(P):
    P = [tuple(c) for c in P]
    m1 = max(c[1] for c in P)
    out = []
    for a in range(1, P[-1][0] + 2):
        for b in range(1, m1 + 2):
            M = P + [(a, b, 1)]
            k, info = analyze(M)
            if k.startswith('C2 untopped'): out.append((k, M))
    return out


def std(M):
    r = subprocess.run([BMS, '-s', S(M)], capture_output=True, text=True)
    return r.stdout.strip() == '1'


def work(batch):
    cnt = collections.Counter(); found = []
    for P in batch:
        for k, M in cands(P):
            cnt[k + ' candidates'] += 1
            if std(M):
                cnt[k + ' standard'] += 1; found.append((k, M))
    return cnt, found


if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); allf = []; seen = set()
    with Pool(int(sys.argv[2])) as pool:
        for c, f in pool.imap_unordered(work, [data[i:i + 100] for i in range(0, len(data), 100)]):
            tot.update(c)
            for k, M in f:
                t = tuple(M)
                if t not in seen: seen.add(t); allf.append((k, M))
    json.dump([[list(c) for c in M] for k, M in allf], open(sys.argv[3], 'w'))
    print('set', sys.argv[1], 'matrices', len(data), 'distinct standard C2 untopped', len(allf))
    for k, v in sorted(tot.items()): print(v, k)
    jumps = sorted((len(M), S(M)) for k, M in allf if 'JUMP' in k)
    for j in jumps[:5]: print('EX JUMP', j)
