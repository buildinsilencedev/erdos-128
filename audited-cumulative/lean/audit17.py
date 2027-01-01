from pathlib import Path
import re,sys
src=sorted([*Path('A').glob('*.lean'),*Path('B').glob('*.lean'),*(x for x in Path('.').glob('*.lean') if x.name!='Audit.lean')])
names=[]
texts=['import Ball16','import Contact16','import Boundary16','import Ties15','import Anchor15','import Flow15','import Dual15','import Moments15','import Faces14','import Rows14','import Rigid14','import Threshold14','import Directed14','import Deficits14','import Variation14','import Shape13','import Hull13','import Prefix13','import JointX','import RouteX','import CompleteX','import GainsX','import UniformX','import DiscrepancyX','import PairsX','import LocalEdge','import EdgeSums','import GainMoment','import PathCount','import Signs','import Branches','import Correction','import IntegerTest','import Experiment','import Tails','import IntervalCost','import Combined','import ClassRound','import Cyclic','import Blowup','import Projection','import Gate','import Rows','import Scaling','import Remainders','import Bounds','import Change','import Certificate','import Refinement','import Exceptional','import Compression','import Directions','import Entering','import PoolLaw','import PairLoss','import Rounding','import Analytic','import Uniform','import Approx','import Duo','import Fields','import Attach','import Close','import Bridge','import Alternative','import Routing','import InsertionSecond','import ExcessMiddle','set_option pp.fullNames true','set_option pp.proofs false']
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
