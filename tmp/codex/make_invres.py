from pathlib import Path
import re
base=Path('/home/koteitan/proofs/trio/Ytosk/lean/Ytosk')
def variables(src,pos):
 a=src.rfind('\nvariable ',0,pos)+1
 b=src.index('\ninclude ',a)
 e=src.index('\n',b+1)
 return src[a:e]+'\n'
def body(src,name):
 a=src.index('theorem '+name)
 b=src.index(':=',a)+2
 e=src.index('\n\n',b)
 return src[b:e].strip()
header='''import Ytosk.V3DiagLoc

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/- Each bridge repeats the corresponding order theorem's input conversion,
   while retaining the invariant produced by the expansion engines. -/
'''
out=header
src=(base/'V3TranslationAllUV3.lean').read_text();pos=src.index('theorem desc3_of_step_enginesV3UU')
out+='\nsection\n'+variables(src,pos)+'\nprivate theorem inv3V3_step_engines :\n    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=\n  '+body(src,'desc3_of_step_enginesV3UU').replace('desc3_V3','inv3V3_all')+'\n\nend\n'
src=(base/'V3TranslationRes.lean').read_text();pos=src.index('theorem desc3_res')
out+='\nsection\n'+variables(src,pos)+'\nprivate theorem inv3V3_res :\n    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=\n  '+body(src,'desc3_res').replace('desc3_of_step_enginesV3UU','inv3V3_step_engines')+'\n\nend\n'
entries={}
for p in base.glob('*.lean'):
 src=p.read_text()
 for m in re.finditer(r'^theorem translation_order_res(\d+)\s*\n',src,re.M):
  n=int(m.group(1))
  if n<=30: entries[n]=(p,src,m.start())
for n in sorted(entries):
 p,src,pos=entries[n]
 name='translation_order_res'+str(n)
 pr=body(src,'desc3_res'+str(n)) if n in (2,3) else body(src,name)
 pr=pr.removesuffix('hA hB hAS hBE hlt').rstrip()
 pr=re.sub(r'(?:translation_order_res|desc3_res)(\d*)',r'inv3V3_res\1',pr)
 out+='\nsection\n'+variables(src,pos)+'\n'+('theorem' if n==30 else 'private theorem')+' inv3V3_res'+str(n)+' :\n    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=\n  '+pr+'\n\nend\n'
 print(n,p.name)
(base/'V3InvRes.lean').write_text(out)
