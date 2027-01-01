from pathlib import Path
import re,sys
src=sorted([*Path('A').glob('*.lean'),*Path('B').glob('*.lean'),*(x for x in Path('.').glob('*.lean') if x.name!='Audit.lean')])
names=[]
texts=['import Fields','import Attach','import Close','import Bridge','import Alternative','import Routing','import InsertionSecond','import ExcessMiddle','set_option pp.fullNames true','set_option pp.proofs false']
for path in src:
    txt=path.read_text()
    assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|implemented_by|unsafe|run_tac|axiom|constant)\b',txt),path
    ns=re.findall(r'^namespace (\S+)',txt,re.M)
    assert len(set(ns))==1,path
    for form,decl in re.findall(r'^(?:noncomputable )?(theorem|lemma|structure|inductive|instance|def|abbrev) (\S+)',txt,re.M):
        name=ns[0]+'.'+decl
        names.append(name)
        texts.extend([('#check @' if form in ('theorem','lemma') else '#print ')+name,'#print axioms '+name])
audit='\n'.join(texts)+'\n'
if len(sys.argv)==1:
    Path('Audit.lean').write_text(audit)
else:
    assert audit==Path('Audit.lean').read_text()
    t=Path(sys.argv[1]).read_text()
    found=re.findall(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",t)
    assert sorted(names)==sorted(k for k,v in found), (set(names)-set(k for k,v in found),len(names),len(found))
    for k,v in found:assert not v or set(v.split(', '))<=set(['propext','Classical.choice','Quot.sound']),(k,v)
    print('Clean transitive audits:',len(found),'public declarations in',len(src),'files')
