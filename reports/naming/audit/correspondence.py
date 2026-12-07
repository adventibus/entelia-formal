"""correspondence.py BEFORE_DUMP AFTER_DUMP PROPOSAL_TSV OUT_TSV
Regenerates correspondence.tsv: one row per source declaration before the refactor (compiler-
generated names excluded) with its name after it, from the audited name map in this folder.
Categories and reasons come from the proposal's rows: PROPOSAL_TSV is
`git show 34a955a^:reports/naming/correspondence.tsv`."""
import re,sys,json,csv,os
HERE=os.path.dirname(os.path.abspath(__file__))
M=json.load(open(f'{HERE}/name-map.json'))
REM=set(json.load(open(f'{HERE}/removed.json')))
MOD=json.load(open(f'{HERE}/module-map.json'))
def heads(p):
    d={}
    for m in re.finditer(r'^@@ ⟪([^⟫]*)⟫ (\S+) module=(\S+)',open(p).read(),re.M): d[m.group(1)]=(m.group(2),m.group(3))
    return d
B=heads(sys.argv[1]); A=heads(sys.argv[2])
GEN=re.compile(r'(^|\.)(rec|recOn|casesOn|noConfusion|noConfusionType|ctorIdx|below|brecOn|binductionOn|ibelow|injEq|inj|sizeOf_spec|eq_\d+|eq_def|match_\d+|proof_\d+|ctorElim|ctorElimType|toCtorIdx|elim|_unfold|mk\.injEq|induct|induct_unfolding|fun_cases)$|(^|\.)_|(^|\.)term|_aux_|^_private|_@|\._hyg|(^|\.)inst[A-Z]|\.match_|\.eq_\d|splitter$|\.below\.|congr_simp$')
LAYER={'Foundation':'Foundation','Execution':'EM','Distributed':'DEM','Specialized':'SEM','CEM':'CEM','Core':'Core'}
# proposal rows: category/reason by (layer, old short, new short)
prop={}
for r in csv.DictReader(open(sys.argv[3]),delimiter='\t'):
    prop.setdefault((r['old'].split('.')[-1],r['new'].split('.')[-1]),[]).append(r)
out=[]
for n,(kind,mod) in sorted(B.items()):
    if GEN.search(n): continue
    layer=LAYER.get(mod.split('.')[1],'?')
    if n in REM:
        new='—'; status='removed (D10)'; amod='—'
    else:
        new=M.get(n,n)
        if new not in A: print('NOT IN AFTER',n,new,file=sys.stderr); continue
        amod=A[new][1]
        status='renamed' if new!=n else ('moved' if amod!=MOD.get(mod,mod) or amod!=mod else 'kept')
        if new==n and amod!=mod: status='module moved'
        elif new==n: status='kept'
    cat=reason=''
    key=(n.split('.')[-1], new.split('.')[-1] if new!='—' else '')
    rows=prop.get(key) or []
    if rows and n!='Entelia.Core.agree_symm': cat=rows[0]['category']; reason=rows[0]['reason']
    elif status=='removed (D10)' or n=='Entelia.Core.agree_symm': cat='duplicate'; reason='D10; proposal section 8'
    elif new.split('.')[-1]==n.split('.')[-1] and status=='renamed': cat='namespace'; reason='follows its type or namespace'
    elif status in ('kept','module moved'): cat='keep'
    else:
        alt=[r for (o,nw),rs in prop.items() if o==n.split('.')[-1] for r in rs]
        cat='changed after the proposal'; reason=('proposed '+alt[0]['new']) if alt else ''
    if status in ('kept','module moved') and cat!='keep': cat='keep'; reason=''
    if status=='renamed' and cat=='keep': cat='namespace'; reason='short name kept; follows its type or namespace'
    out.append([layer,kind,n,new,status,mod,amod,cat,reason])
w=csv.writer(open(sys.argv[4],'w'),delimiter='\t',lineterminator='\n')
w.writerow(['layer','kind','old','new','status','module_before','module_after','category','reason'])
w.writerows(out)
from collections import Counter
print(len(out),Counter(r[4] for r in out),Counter(r[0] for r in out),file=sys.stderr)
print('no proposal row:',sum(1 for r in out if not r[7]),file=sys.stderr)
