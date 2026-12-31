"""Independent shape and assumption guard on the Lean export, not a proof checker."""
from pathlib import Path
import json,hashlib,sys,re
def require(test,msg):
    if not test: raise ValueError(msg)
def audit(work, expected):
    work=Path(work)
    names={0:''}; proofs={}; axioms=set()
    data=work/'bundle.ndjson'
    for line in data.open(encoding='utf-8'):
        r=json.loads(line)
        if 'in' in r:
            rec=r.get('str',r.get('num'))
            prefix=names[rec['pre']]
            names[r['in']]=(prefix+'.' if prefix else '')+str(rec.get('str',rec.get('i',rec.get('num'))))
        if 'thm' in r:
            th=r['thm']
            proofs[names[th['name']]]=th['value']
        if 'axiom' in r:
            axioms.add(names[r['axiom']['name']])
    targets=(work/'endpoints.txt').read_text().splitlines()
    require(len(set(targets))==len(targets)==expected,'endpoint count drift')
    require(set(targets)<=set(proofs),'missing results: '+str(set(targets)-set(proofs)))
    require(axioms=={'propext','Quot.sound','Classical.choice'},'exported axioms: '+str(axioms))
    print('SHA-256 of export:',hashlib.sha256(data.read_bytes()).hexdigest())
    print('Axioms in transitive export:',sorted(axioms))
    for name in targets:
        require(isinstance(proofs[name],int),'proof missing')
        print('proof',name)
    print('named endpoints with proof values:',len(targets))
    for path in sorted((Path(__file__).resolve().parent/'lean').glob('*.lean')):
        s=path.read_text(encoding='utf-8')
        require(s.startswith('module\n') and len(s.splitlines())<=10000,path.name)
        s=re.sub(r'/-.*?-/','',s,flags=re.S)
        s=re.sub(r'--[^\n]*','',s)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b',s),path.name)
if __name__=='__main__': audit(sys.argv[1],int(sys.argv[2]))
