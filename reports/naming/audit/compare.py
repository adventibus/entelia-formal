"""compare.py NAME_MAP.json BEFORE_DUMP AFTER_DUMP [MODULE_MAP.json] [REMOVED.json]
Applies the name map to every ⟪name⟫ (and @@ header, fields lists) of the before dump and
compares it with the after dump per constant: kind, type, value (defs and opaque definitions;
theorem proofs are not dumped), inductive, constructor and structure-field records, axioms.
Compiler-generated names are paired by the normalizations below. Exit status 0 iff equal."""
import json,re,sys
M=json.load(open(sys.argv[1]))
for k,v in list(M.items()):
    mk=re.match(r'_private\.(.*?)\.0\.(.*)$',k); mv=re.match(r'_private\.(.*?)\.0\.(.*)$',v)
    if mk and mv: M.setdefault(mk.group(2),mv.group(2))
FIELD={}
for k,v in M.items():
    if k.rsplit('.',1)[-1]!=v.rsplit('.',1)[-1]: FIELD.setdefault(k.rsplit('.',1)[-1],set()).add(v.rsplit('.',1)[-1])
B=sys.argv[2]; A=sys.argv[3]
MOD=json.load(open(sys.argv[4])) if len(sys.argv)>4 and sys.argv[4]!='-' else {}
REM=set(json.load(open(sys.argv[5]))) if len(sys.argv)>5 else set()
def priv(n):
    # private names _private.<module>.0.<name>
    m=re.match(r'_private\.(.*?)\.0\.(.*)$',n)
    if not m: return M.get(n,n)
    modn,rest=m.groups()
    full=M.get(n)
    if full: return full
    return '_private.'+MOD.get(modn,modn)+'.0.'+M.get(rest,rest)
def pmap(n):
    if n in M: return M[n]
    parts=n.split('.')
    for j in range(len(parts)-1,0,-1):
        p='.'.join(parts[:j])
        if p in M: return M[p]+'.'+'.'.join(parts[j:])
    return n
MODMANG=sorted(((o.replace('.','_'),n.replace('.','_')) for o,n in MOD.items()),key=lambda p:-len(p[0]))
def modmang(n):
    # notation auxiliaries embed their module, mangled: _aux_Entelia_CEM_Proofs_Preserve___...
    if '_aux_' not in n and '_private_' not in n: return n
    for o,nn in MODMANG:
        n=re.sub(re.escape(o)+r'(?=_)',nn,n)
    return n
def hygname(n):
    return re.sub(r'_@\.([A-Za-z0-9_.]+?)\.(\d+)\._hyg',lambda mm:'_@.'+MOD.get(mm.group(1),mm.group(1))+'.'+mm.group(2)+'._hyg',n)
def mapname(n):
    if '_@.' in n:
        head,tail=n.split('._@.',1)
        return mapname(head)+'.'+hygname('_@.'+tail)
    m=re.match(r'_private\.(.*?)\.0\.(.*)$',n)
    if m: return '_private.'+MOD.get(m.group(1),m.group(1))+'.0.'+modmang(pmap(m.group(2)))
    return modmang(pmap(n))
def load(f,mapit):
    D={};cur=None
    for line in open(f):
        line=line.rstrip('\n')
        if line.startswith('@@ '):
            m=re.match(r'@@ ⟪(.*?)⟫ (\S+) module=(\S+)',line)
            n=m.group(1)
            if mapit: n=mapname(n)
            cur=n; D[cur]={'kind':m.group(2),'module':m.group(3),'rest':[],'orig':m.group(1)}
            continue
        if mapit:
            line=re.sub(r'⟪(.*?)⟫',lambda mm:'⟪'+mapname(mm.group(1))+'⟫',line)
            # hygienic names carry their module: _@.<module>.<hash>._hygCtx
            line=re.sub(r'_@\.([A-Za-z0-9_.]+?)\.(\d+)\._hyg',lambda mm:'_@.'+MOD.get(mm.group(1),mm.group(1))+'.'+mm.group(2)+'._hyg',line)
        D[cur]['rest'].append(line)
    return D
a=load(A,False)
# generated declarations: auto-named instances (inst<Class><Type>) follow the renamed type
GEN={}
pairs=sorted({(o.rsplit('.',1)[-1],n.rsplit('.',1)[-1]) for o,n in M.items() if o.rsplit('.',1)[-1]!=n.rsplit('.',1)[-1]},key=lambda p:-len(p[0]))
MANG=sorted({(o.replace('.','_'),n.replace('.','_')) for o,n in M.items() if o!=n and not o.startswith('_private')},key=lambda p:-len(p[0]))
b0=load(B,True)
miss0=set(b0)-set(a); new0=set(a)-set(b0)
for m in sorted(miss0):
    parts=m.split('.')
    cands=set()
    for i,p in enumerate(parts):
        if p.startswith('inst'):
            for ol,nl in pairs:
                if p.endswith(ol):
                    q=parts[:i]+[p[:-len(ol)]+nl]+parts[i+1:]
                    if '.'.join(q) in new0: cands.add('.'.join(q))
    if not cands:
        # an auto-named instance whose type moved to another namespace: same tail, unique
        for i,p in enumerate(parts):
            if p.startswith('inst'):
                for ol,nl in pairs+[('','')]:
                    if ol and not p.endswith(ol): continue
                    tail='.'.join([p[:len(p)-len(ol)]+nl if ol else p]+parts[i+1:])
                    hits=[x for x in new0 if x.endswith('.'+tail)]
                    if len(hits)==1: cands.add(hits[0])
                break
        if len(cands)>1: cands=set()
    if not cands and m.startswith('_private.') and re.search(r'\.(match_\d+|eq_\d+|splitter|_sparseCasesOn_\d+|proof_\d+|_proof_\d+|eq_def|induct)',m):
        # equation lemmas and splitters are generated in the module whose proof needs them
        tail=m.split('.0.',1)[1]
        hits=[x for x in new0 if x.startswith('_private.') and x.split('.0.',1)[1]==tail]
        if len(hits)==1: cands.add(hits[0])
    if not cands and '.below.' in m:
        # auxiliary .below inductives of structural recursion mirror the constructors
        last=m.rsplit('.',1)[-1]
        for nl in FIELD.get(last,()):
            q=m[:-len(last)]+nl
            if q in new0: cands.add(q)
    if not cands and '_aux_' in m:
        for o,n in MANG:
            if o in m:
                q=m.replace(o,n)
                if q in new0: cands.add(q)
    if len(cands)==1: GEN[m]=cands.pop()
# GEN keys are already-mapped names; translate back by composing
INV={}
for k,v in GEN.items(): INV[k]=v
json.dump(GEN,open(sys.argv[3]+'.generated.json','w'),indent=0,ensure_ascii=False)
print('generated declaration pairs:',len(GEN))
_old=mapname
def mapname(n):
    r=_old(n)
    if r in INV: return INV[r]
    # generated prefix (e.g. inst...Ref.decEq)
    parts=r.split('.')
    for j in range(len(parts)-1,0,-1):
        p='.'.join(parts[:j])
        if p in INV: return INV[p]+'.'+'.'.join(parts[j:])
    return r
b=load(B,True)
for r in REM: b.pop(mapname(r),None)
miss=sorted(set(b)-set(a)); new=sorted(set(a)-set(b))
def reprnorm(n,lines,before):
    # derived Repr: field-name strings follow renamed fields; nest widths follow their lengths
    if not re.search(r'\.instRepr[^.]*\.repr$',n): return lines
    out=[]
    for x in lines:
        if before:
            x=re.sub(r'⟪Std.Format.text⟫ "([A-Za-z_][A-Za-z0-9_]*)"',lambda m:'⟪Std.Format.text⟫ "'+(next(iter(FIELD[m.group(1)])) if len(FIELD.get(m.group(1),()))==1 else m.group(1))+'"',x)
        x=re.sub(r'\(\(\(⟪OfNat.ofNat⟫.\{0\} ⟪Int⟫\) \d+\) \(⟪instOfNat⟫ \d+\)\)','NEST',x)
        out.append(x)
    return out
def auxnorm(n,lines,before):
    if '_aux_' not in n and not re.search(r'\.term[A-Za-z0-9_]*$',n): return lines
    # syntax kinds of a local notation carry the declaration's own namespace
    oc=re.sub(r'^_private\..*?\.0\.','',b[n]['orig']).split('.'); nc=re.sub(r'^_private\..*?\.0\.','',n).split('.')
    nsren=[(p,q) for p,q in zip(oc,nc) if p!=q] if len(oc)==len(nc) else []
    # and the private-name prefix carries the module
    mo=re.match(r'^_private\.(.*?)\.0\.',b[n]['orig']); mn=re.match(r'^_private\.(.*?)\.0\.',n)
    if mo and mn:
        a_,b_=mo.group(1).split('.'),mn.group(1).split('.')
        if len(a_)==len(b_):
            nsren+=[(p,q) for p,q in zip(a_,b_) if p!=q]
    out=[]
    for x in lines:
        # the private-name prefix of a syntax kind, built as a chain of mkStr: compare it as a module name
        def privmod(m):
            mod_='.'.join(re.findall(r'"([^"]*)"',m.group(1)))
            if before: mod_=MOD.get(mod_,mod_)
            return '⟪Lean.Name.anonymous⟫) PRIV<'+mod_+'>'
        x=re.sub(r'⟪Lean\.Name\.anonymous⟫\) "_private"\)\)((?: "[^"]*"\)\))+)(?= \(\(\(⟪OfNat)',privmod,x)
        def hygmod(m):
            mod_='.'.join(re.findall(r'"([^"]*)"',m.group(1)))
            if before: mod_=MOD.get(mod_,mod_)
            return '"_@")) HYG<'+mod_+'>'
        x=re.sub(r'"_@"\)\)((?: "[^"]*"\)\))+)(?= \(\(\(⟪OfNat)',hygmod,x)
        x=re.sub(r'(\(\(⟪Lean\.Name\.mkStr⟫ )+','MKSTR* ',x)
        if before:
            for p,q in nsren: x=x.replace('"'+p+'"','"'+q+'"')
            one=lambda w:next(iter(FIELD[w])) if len(FIELD.get(w,()))==1 else w
            # the identifier written in the notation: its source text and its macro-scoped name
            x=re.sub(r'\(⟪String\.toRawSubstring\'⟫ "([^"]*)"\)',lambda m:'(⟪String.toRawSubstring\'⟫ "'+one(m.group(1))+'")',x)
            x=re.sub(r'\(⟪Lean\.addMacroScope⟫ #(\d+)\) \(⟪Lean\.Name\.mkStr1⟫ "([^"]*)"\)',lambda m:'(⟪Lean.addMacroScope⟫ #'+m.group(1)+') (⟪Lean.Name.mkStr1⟫ "'+one(m.group(2))+'")',x)
            # its pre-resolved declaration name, built as mkStrK "Entelia" ... "Last"
            def fixchain(m):
                parts=re.findall(r'"([^"]*)"',m.group(0)); full='.'.join(parts)
                nf=M.get(full,full).split('.')
                if len(nf)!=len(parts): return m.group(0)
                t=m.group(0)
                for p,q in zip(parts,nf): t=t.replace('"'+p+'"','"'+q+'"',1)
                return t
            x=re.sub(r'⟪Lean\.Name\.mkStr\d⟫ "Entelia"\)(?: "[^"]*"\))+',fixchain,x)
            for o,nn in MANG: x=x.replace(o,nn)
        out.append(x)
    return out
AUXGEN=[]
REPRGEN=[]
diff=[]
for n in b:
    if n in a and (b[n]['kind'],b[n]['rest'])!=(a[n]['kind'],a[n]['rest']):
        if (b[n]['kind'],reprnorm(n,b[n]['rest'],True))==(a[n]['kind'],reprnorm(n,a[n]['rest'],False)): REPRGEN.append(n)
        elif (b[n]['kind'],auxnorm(n,b[n]['rest'],True))==(a[n]['kind'],auxnorm(n,a[n]['rest'],False)): AUXGEN.append(n)
        else: diff.append(n)
print('notation auxiliaries equal up to the renamed identifiers in their syntax strings:',len(AUXGEN))
print('derived Repr bodies equal up to field-name strings and nest widths:',REPRGEN)
print(f'before {len(b)} after {len(a)} missing {len(miss)} new {len(new)} differing {len(diff)}')
for n in miss[:30]: print(' MISSING',n)
for n in new[:30]: print(' NEW',n)
for n in diff[:20]:
    print(' DIFF',n)
    for x,y in zip(b[n]['rest'],a[n]['rest']):
        if x!=y:
            i=next(k for k in range(min(len(x),len(y))+1) if k==min(len(x),len(y)) or x[k]!=y[k])
            print('   B',x[max(0,i-150):i+150]); print('   A',y[max(0,i-150):i+150]); break
sys.exit(1 if (miss or new or diff) else 0)
