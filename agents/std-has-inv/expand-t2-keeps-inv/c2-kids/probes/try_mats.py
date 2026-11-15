import sys
from c2lib import *
for s in sys.argv[1:]:
    M = parse(s)
    print(mstr(M), 'std', std(M), 'belowSRO', M < SRO)
    fr = c2frame(M)
    if fr is None: print('  not a C2 frame'); continue
    C = fr.pop('C'); print('  ', fr); fr['C'] = C
    if fr['c0'] is not None: print('  fields', fields(M, fr))
