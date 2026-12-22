import re,json,subprocess
import os
# the root of the repository that the generator writes to (a variable: LEANIFY_ROOT)
R=os.environ.get('LEANIFY_ROOT','/home/claude/wc/d3/').rstrip('/')+'/'
OUT=os.path.dirname(os.path.abspath(__file__))+'/'
class Batch:
    def __init__(s):
        s.p=R+'Leanify/Library/Types.lean'; s.src=open(s.p).read()
        seg=s.src[s.src.index('namespace SegA\n'):]
        s.seg=seg
        ks=[int(x) for x in re.findall(r'-- K0 \+ (\d+)\n',seg)]; cs=[int(x) for x in re.findall(r'-- C0 \+ (\d+)\n',seg)]
        s.lastK=max(ks) if ks else -1; s.lastC=max(cs) if cs else -1
        s.k=s.lastK+1; s.c=s.lastC+1
        s.classes=[];s.kmods=[];s.kinds=[];s.consts=[];s.notions=[];s.nouns=[];s.mods=[];s.wr=[];s.claims=[];s.done=[];s.imps=[];s.meths=[]
    def K(s,lean):
        m=re.search(r'lean := w!"'+re.escape(lean)+r'"[^\n]*-- K0 \+ (\d+)',s.seg); assert m,lean; return int(m.group(1))
    def const(s,ty,tex,lean,needs,wrapper,mathlib=None):
        s.consts.append(f'  ({ty}, w!"{tex}", w!"Leanify.Types.{lean}", {needs}),  -- C0 + {s.c}')
        s.wr.append(wrapper); s.c+=1
        if mathlib: s.done.append(mathlib)
        return s.c-1
    def mod(s,ph,ty,pred,doc,pre=False):
        s.mods.append(f'  {{ phrase := phrase!"{ph}", prenominal := {"true" if pre else "false"}, ty := {ty},\n    pred := {pred},\n    doc := "{doc}" }},')
    def notion(s,ph,ty,value,doc):
        s.notions.append(f'  {{ name := phrase!"{ph}", ty := {ty}, value := {value},\n    doc := "{doc}" }},')
    def claim(s,label,sent,tac,vocab='types'): s.claims.append((label,sent,tac,vocab))
    def write(s,tag):
        src=s.src; s.tag=tag[1:]
        def ins(marker,decl,items):
            nonlocal src
            if not items: return
            i=src.index(decl,src.index(marker))+len(decl)
            block='\n'.join(items)+'\n'
            if src[i]==']': block=block.rstrip('\n').rstrip(',')+'\n'
            src=src[:i]+block+src[i:]
        if s.classes:
            s.classes[-1]=s.classes[-1].replace(' },  -- K0',' }]  -- K0')
            if s.lastK<0:
                d='def classes : List TyCon := [\n'; i=src.index(d,src.index('«SegA: classes»'))+len(d)
                src=src[:i]+'\n'.join(s.classes).replace(' }]  -- K0',' }  -- K0')+'\n'+src[i:]
            else:
                m=re.search(r' \}(\]?)  -- K0 \+ %d\n'%s.lastK,src); assert m
                body='\n'.join(s.classes)
                if m.group(1)=='': body=body.replace(' }]  -- K0',' }  -- K0')
                src=src[:m.start()]+' },  -- K0 + %d\n'%s.lastK+body+'\n'+src[m.end():]
        if s.consts:
            # (the constants go to the last table of the segment up to 100 entries, and then to new tables of 100
            # each, `def tableN`, added to `def table := table1 ++ …`: a list literal of several hundred entries
            # exceeds the recursion depth of the code generator)
            m=re.search(r'\)(\]?)( *)-- C0 \+ %d\n'%s.lastC,src); assert m
            lastdef=[d for d in re.finditer(r'def (table\d+) : List \(Ty × Codes × Codes × List Ty\) := \[\n',src[:m.start()])][-1]
            have=len(re.findall(r'-- C0 \+ \d+\n',src[lastdef.end():m.end()]))
            room=max(0,100-have); first=s.consts[:room]; rest=s.consts[room:]
            closed=m.group(1)==']'
            def closelast(body):
                i=body.rindex('),  -- C0'); return body[:i]+')]  -- C0'+body[i+len('),  -- C0'):]
            if first:
                body='\n'.join(first)
                if closed: body=closelast(body)
                else:
                    i=body.rindex('),  -- C0'); body=body[:i]+')  -- C0'+body[i+len('),  -- C0'):]
                src=src[:m.start()]+'),  -- C0 + %d\n'%s.lastC+body+'\n'+src[m.end():]
                m=re.search(r'\)(\]?)( *)-- C0 \+ %d\n'%(s.lastC+len(first)),src); assert m
            pos=m.end()
            if not closed:
                # (the table closes with a line `]` of its own after its last entry)
                assert src[pos:pos+2]==']\n',repr(src[pos:pos+20]); pos+=2
            n0=int(re.findall(r'table(\d+)',lastdef.group(1))[0])
            names=[]; chunks=[rest[i:i+100] for i in range(0,len(rest),100)]
            for j,ch in enumerate(chunks):
                nm='table%d'%(n0+1+j); names.append(nm)
                body=closelast('\n'.join(ch))
                blk='def %s : List (Ty × Codes × Codes × List Ty) := [\n'%nm+body+'\n'
                src=src[:pos]+blk+src[pos:]; pos+=len(blk)
            if names:
                mt=re.search(r'(def table : List \(Ty × Codes × Codes × List Ty\) := table1[^\n]*)\n',src[pos:]); assert mt
                a=pos+mt.start(1); e=pos+mt.end(1)
                src=src[:a]+src[a:e]+''.join(' ++ '+x for x in names)+src[e:]
        # (the entries of each list go to lists of their own, `def notionsZ1 : List Notion := [ … ]` before the
        # marker of the list, at most 80 entries each, joined to the end of the segment's list: `… ] ++ notionsZ1`;
        # the segment's lists are near the recursion depth of the code generator)
        def sep(marker,name,T,items,nextmarker):
            nonlocal src
            if not items: return
            chunks=[items[i:i+80] for i in range(0,len(items),80)]
            names=[]; blocks=''
            for ch in chunks:
                k=1
                while f'def {name}{s.tag}{k} :' in src or f'{name}{s.tag}{k}' in names: k+=1
                nm=f'{name}{s.tag}{k}'; names.append(nm)
                body='\n'.join(ch).rstrip(',')
                blocks+=f'def {nm} : List {T} := [\n'+body+']\n'
            a=src.index('-- '+marker); src=src[:a]+blocks+src[a:]
            # (the end of the segment's own list: before the chunks of the next list, which an earlier batch put
            # in front of the next marker, or before that marker; the new chunks go at the end of its last line)
            d=src.index(f'def {name} : List {T} := [',src.index('-- '+marker))
            nb=src.index('-- '+nextmarker,d)
            nd=src.find('\ndef ',d+1)
            if 0<=nd<nb: nb=nd
            close=src.rindex(']',0,nb); eol=src.index('\n',close)
            src=src[:eol]+''.join(' ++ '+x for x in names)+src[eol:]
        sep('«SegA: nouns of types»','kinds','Noun',s.kinds,'«SegA: modifiers of nouns of types»')
        sep('«SegA: modifiers of nouns of types»','kindMods','Modifier',s.kmods,'«SegA: nouns»')
        sep('«SegA: nouns»','nouns','Noun',s.nouns,'«SegA: modifiers»')
        sep('«SegA: modifiers»','mods','Modifier',s.mods,'«SegA: notions»')
        sep('«SegA: notions»','notions','Notion',s.notions,'«SegA: notations»')
        # (methods of the segment: notation on its types, `def methods` after the notations marker)
        if s.meths:
            m0='-- «SegA: notations»\ndef methods : List Method := []\n'
            if m0 in src:
                src=src.replace(m0,'-- «SegA: notations»\ndef methods : List Method := [\n'+',\n'.join(s.meths)+']\n')
            else:
                d='def methods : List Method := [\n'; i=src.index(d,src.index('«SegA: notations»'))+len(d)
                src=src[:i]+',\n'.join(s.meths)+',\n'+src[i:]
        open(s.p,'w',newline='\n').write(src)
        p=R+'Leanify/Library/TypesModel/Base.lean'; t=open(p).read()
        old='noncomputable abbrev argminOf {α β : Type} [Nonempty α] [LT β] [WellFoundedLT β]'
        assert t.count(old)==1
        t=t.replace(old,'\n'.join(s.wr)+'\n'+old)
        imps=['import '+i for i in s.imps if 'import '+i+'\n' not in t]
        if imps:
            a='-- «SegA: imports» (after this line)\n'; assert a in t
            t=t.replace(a,a+'\n'.join(imps)+'\n')
        open(p,'w',newline='\n').write(t)
        json.dump({'claims':s.claims,'done':s.done},open(OUT+f'{tag}.json','w',newline='\n'))
        print(len(s.classes),len(s.consts),len(s.claims),len(s.done))
def articles(tag,base,title,desc,n=18,start=1):
    """Test articles from the claims of the batch: tests/<base>1, <base>2, ... (at most n claims
    each), the claims of one vocabulary together (`types`, then `types,complex`)."""
    allc=json.load(open(OUT+f'{tag}.json'))['claims']
    vocabs=[]
    for c in allc:
        if c[3] not in vocabs: vocabs.append(c[3])
    parts=[]
    for v in vocabs:
        cl=[c for c in allc if c[3]==v]
        parts+=[(v,cl[i:i+n]) for i in range(0,len(cl),n)]
    names=[]
    for i,(v,part) in enumerate(parts):
        name=f'{base}{i+start}'; names.append(name)
        subprocess.run(['python3','scripts/mathlib_item.py','article','new',name,'--region','SegA','--title',title,'--desc',desc],capture_output=True,text=True,cwd=R)
        if v!='types':
            d=R+f'tests/{name}/'
            t=open(d+'Article.lean').read(); imp='import Leanify.Library.TypesModel\n'; assert imp in t
            open(d+'Article.lean','w',newline='\n').write(t.replace(imp,imp+''.join(f'import Leanify.Library.{x.capitalize()}Model\n' for x in v.split(',') if x!='types')))
            fs=v.split(',')
            for f,a,b_ in [('check.args','--vocab types','--vocab '+v),('article.tex','[vocab=types]','[vocab={'+v+'}]'),
                           ('Compiled.lean','Leanify.Fields.select ["types"]','Leanify.Fields.select ['+', '.join('"'+x+'"' for x in fs)+']')]:
                t=open(d+f).read(); assert a in t,(f,a); open(d+f,'w',newline='\n').write(t.replace(a,b_))
        for lab,sent,tac,_ in part:
            r=subprocess.run(['python3','scripts/mathlib_item.py','article','add',name,lab,sent,tac],capture_output=True,text=True,cwd=R)
            if 'added' not in r.stdout: print(lab, r.stdout[-300:], r.stderr[-300:])
        # (a claim whose meaningfulness is not `True` (a guard: `n ∈ ℕ` of a power or a multiple): its
        # tactic is `M:<proof of meaningfulK>|||<proof of claimK>`, put in place of `True.intro`)
        pf=R+f'tests/{name}/Proofs.lean'; ptxt=open(pf).read()
        ptxt=re.sub(r'⟨True\.intro, by\n  unfold claim(\d+); M:(.*?)\|\|\|',lambda m: f'⟨by unfold meaningful{m.group(1)}; {m.group(2)}, by\n  unfold claim{m.group(1)}; ',ptxt)
        open(pf,'w',newline='\n').write(ptxt)
        r=subprocess.run(['python3','scripts/mathlib_item.py','article','refresh',name],capture_output=True,text=True,cwd=R)
        # (the notations of the article, `We write $F_n$ for …`: their well-definedness, `wellDefinedK`, is
        # `True` for a notion of the vocabulary that has no condition; `definedK` says so, or the
        # certificate assumes it)
        m=re.search(r'article\.tex: (\d+) definitions',r.stdout+r.stderr)
        if m and int(m.group(1))>0:
            ptxt=open(pf).read(); anchor=f'open {name} Leanify.Types\n'
            if anchor in ptxt and 'theorem defined0' not in ptxt:
                ptxt=ptxt.replace(anchor,anchor+'\n'+''.join(f'theorem defined{k} : wellDefined{k} := trivial\n' for k in range(int(m.group(1)))))
                open(pf,'w',newline='\n').write(ptxt)
        print(name,v); print('\n'.join(l[:330] for l in (r.stdout+r.stderr).strip().split('\n')[-14:]))
    return names
def mark(tag,note):
    d=json.load(open(OUT+f'{tag}.json'))['done']; bad=[]
    for n in d:
        r=subprocess.run(['python3','scripts/mathlib_item.py','mark',n,'done',note],capture_output=True,text=True,cwd=R)
        if ': done' not in r.stdout: bad.append((n,(r.stdout+r.stderr)[-100:]))
    print(len(d),bad)
