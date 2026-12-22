# Batch Z, checkpoint 5 (`bZ5`), wave 2 of full Mathlib support: the category theory rows of /tmp/probe/wave2_ct.tsv
# by uses after checkpoint 4 (and two rows of checkpoint 4 reopened, `tensorLeft`, `tensorRight`), said through the
# sorts of batch U (categories as types with `Leanify.Types.SmallCategory`, functors `Leanify.Types.UFunctorOf C D`).
# INCREMENTAL: run on the repository AFTER checkpoints 1-4 (gen.py `bZ`, gen2.py `bZ2`, gen3.py `bZ3`, gen4.py `bZ4`)
# and batch U checkpoint 1; every class and constant number is taken from the state of the repository at
# LEANIFY_ROOT (lib.Batch).
#   LEANIFY_ROOT=/path/to/leanify python3 gen5.py     writes Types.lean / TypesModel/Base.lean, bZ5.json
# Every new Lean name of TypesModel/Base.lean starts with `Z` (`Leanify.Types.ZFunctorIsIsoOf`).
import sys,os,re; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lib import *
b=Batch()
# (for REPORT.md: the phrases and the test claims of each Mathlib row, written to bZ.rows.json)
ROWS={}; _LAST=[None]
def _row(m):
    return ROWS.setdefault(m,{'phrases':[],'claims':[]})
_const=b.const
def _const_(ty,tex,lean,needs,wrapper,mathlib=None):
    c=_const(ty,tex,lean,needs,wrapper,None)
    if mathlib:
        b.done.append(mathlib)
    return c
b.const=_const_
LEDGERMOD={l.split('\t')[3]: l.rstrip('\n').split('\t')[15] for l in open(R+'mathlib-gap/ledger.tsv',encoding='utf-8') if l.count('\t')>14}
LEDGER=set(LEDGERMOD)
class _Done(list):
    def append(self,m):
        if m not in self and m in LEDGER: list.append(self,m)
        _LAST[0]=m; _row(m)
b.done=_Done()
class _Ph(list):
    def append(self,x):
        list.append(self,x)
        for ph in re.findall(r'(?:phrase|name) := phrase!"([^"]*)"|subsetNoun phrase!"([^"]*)"|relationNoun phrase!"([^"]*)"|sing := phrase!"([^"]*)"',x):
            for q in ph:
                if q and _LAST[0]: _row(_LAST[0])['phrases'].append(q)
b.mods=_Ph(); b.notions=_Ph(); b.nouns=_Ph(); b.kmods=_Ph(); b.kinds=_Ph()
_claim=b.claim
def _claim_(label,sent,tac,vocab='types'):
    # (`$1$ lies in the …` of a substructure: proved by the helpers ZOneMem / ZZeroMem of the model)
    if not tac and re.search(r'Then \$1\$ lies in the ',sent): tac='intros; apply ZOneMem'
    elif not tac and re.search(r'Then \$0\$ lies in the ',sent): tac='intros; apply ZZeroMem'
    _claim(label,sent,tac,vocab)
    if _LAST[0]: _row(_LAST[0])['claims'].append(label)
b.claim=_claim_
def alias(name,main):
    """a row said by the entry of another row (`AddSubgroup.index` by `AddSubgroup.relIndex`)"""
    if name in LEDGER and name not in b.done: list.append(b.done,name)
    ROWS[name]={'alias':main,'phrases':[],'claims':[]}
SCR=os.environ.get('SCRATCH')
def op(n): return r'\\operatorname{'+n+'}'
F1='[P]'; F2='[P, Q]'; F3='[P, Q, .par 2]'
SS='(SP ⟶ .prop)'; SSQ='(SQ ⟶ .prop)'

# ------------------------------------------------------------------ helpers of the model (no constants)
# (the helpers of the model, `ZSubOf`, `ZFilOf`, `ZOneMem`, `ZZeroMem`, come with checkpoint 1)
ST={
 'Subgroup':      ('{α : Type} [Group α]','[cls 4]','Subgroup α',F1),
 'AddSubgroup':   ('{α : Type} [AddGroup α]','[cls 168]','AddSubgroup α',F1),
 'AddSubgroupC':  ('{α : Type} [AddCommGroup α]','[cls 24]','AddSubgroup α',F1),
 'Submonoid':     ('{α : Type} [Monoid α]','[cls 3]','Submonoid α',F1),
 'SubmonoidC':    ('{α : Type} [CommMonoid α]','[cls 80]','Submonoid α',F1),
 'AddSubmonoid':  ('{α : Type} [AddMonoid α]','[cls 167]','AddSubmonoid α',F1),
 'AddSubmonoidC': ('{α : Type} [AddCommMonoid α]','[cls 169]','AddSubmonoid α',F1),
 'Subsemigroup':  ('{α : Type} [Semigroup α]','[cls 79]','Subsemigroup α',F1),
 'AddSubsemigroup':('{α : Type} [AddSemigroup α]','[cls 215]','AddSubsemigroup α',F1),
 'Subring':       ('{α : Type} [Ring α]','[cls 10]','Subring α',F1),
 'Subsemiring':   ('{α : Type} [Semiring α]','[cls 142]','Subsemiring α',F1),
 'Subfield':      ('{α : Type} [Field α]','[cls 12]','Subfield α',F1),
 'Ideal':         ('{α : Type} [CommRing α]','[cls 11]','Ideal α',F1),
 'IdealR':        ('{α : Type} [Ring α]','[cls 10]','Ideal α',F1),
 'Submodule':     ('{α β : Type} [Ring β] [AddCommGroup α] [Module β α]','[cls 10 Q, cls 24, clsOver 35 Q]','Submodule β α',F2),
 'SubmoduleC':    ('{α β : Type} [CommRing β] [AddCommGroup α] [Module β α]','[cls 11 Q, cls 24, clsOver 35 Q]','Submodule β α',F2),
 'Subalgebra':    ('{α β : Type} [CommRing β] [Ring α] [Algebra β α]','[cls 11 Q, cls 10, clsOver 37 Q]','Subalgebra β α',F2),
 'IntermediateField':('{α β : Type} [Field β] [Field α] [Algebra β α]','[cls 12 Q, cls 12, clsOver 37 Q]','IntermediateField β α',F2),
 'LieSubalgebra': ('{α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α]','[cls 11 Q, cls 96, clsOver 97 Q]','LieSubalgebra β α',F2),
}
# the substructure that a set generates (the default of `ZSubOf`)
GEN={'Subgroup':'Subgroup.closure','AddSubgroup':'AddSubgroup.closure','AddSubgroupC':'AddSubgroup.closure',
 'Submonoid':'Submonoid.closure','SubmonoidC':'Submonoid.closure','AddSubmonoid':'AddSubmonoid.closure',
 'AddSubmonoidC':'AddSubmonoid.closure','Subsemigroup':'Subsemigroup.closure','AddSubsemigroup':'AddSubsemigroup.closure',
 'Subring':'Subring.closure','Subsemiring':'Subsemiring.closure','Subfield':'Subfield.closure','Ideal':'Ideal.span',
 'IdealR':'Ideal.span','Submodule':'Submodule.span β','SubmoduleC':'Submodule.span β','Subalgebra':'Algebra.adjoin β',
 'IntermediateField':'IntermediateField.adjoin β','LieSubalgebra':'LieSubalgebra.lieSpan β α'}
def SUB(st,s='s',ty=None):
    """the substructure of type `st` whose set is `s`, and the one that `s` generates where there is none"""
    T=ST[st][2] if ty is None else ST[st][2].replace('α',ty)
    return f'(ZSubOf (S := {T}) {s} ({GEN[st]} {s}))'
def KK(tys): return 'k' if tys==F1 else 'kk'
def wrname(n): return 'Z'+n+'Of'

# ------------------------------------------------------------------ templates
def subsetnoun(sing,plural,st,lean,doc,mathlib=None):
    """a noun of the subsets that are a structure: `Let $H$ be an additive subgroup of $G$`."""
    bind,needs,T,tys=ST[st]
    n=wrname(lean)
    c=b.const('SP ⟶ .prop',op(lean),n,needs,
      f'abbrev {n} {bind} (s : Set α) : Prop := ∃ K : {T}, (K : Set α) = s',mathlib)
    b.nouns.append(f'  subsetNoun phrase!"{sing}" phrase!"{plural}" ({KK(tys)}1 (C0 + {c})) "{doc}",')
    return c
def spred(mathlib,lean,st,body,phrases,doc,pre=True,nouns=(),bind=None,needs=None):
    """a predicate of a substructure: an adjective of the subset (`$H$ is normal`), or a noun (`a Cartan subalgebra`)."""
    bind0,needs0,T,tys=ST[st]
    bind=bind or bind0; needs=needs or needs0
    n=wrname(lean)
    c=b.const('SP ⟶ .prop',op(lean),n,needs,
      f'abbrev {n} {bind} (s : Set α) : Prop := ∃ K : {T}, (K : Set α) = s ∧ {body("K")}',mathlib)
    for ph in phrases:
        b.mod(ph,'SP',f'close <| lamT SP (fun _ => tt) ({KK(tys)}1 (C0 + {c}))',doc,pre=pre)
    for sing,plural in nouns:
        b.nouns.append(f'  subsetNoun phrase!"{sing}" phrase!"{plural}" ({KK(tys)}1 (C0 + {c})) "{doc}",')
    return c
def stype(mathlib,lean,st,expr,phrases,doc,needs=None,bind=None):
    """a substructure of the whole type (`the nilradical of $R$`): a notion of the type, named as the set of
    its elements, whose value does not depend on that set (as `exponential characteristic of`)."""
    bind0,needs0,T,tys=ST[st]
    bind=bind or bind0; needs=needs or needs0
    n=wrname(lean)
    c=b.const('SP',op(lean),n,needs,
      f'abbrev {n} {bind} : Set α := (({expr}) : Set α)',mathlib)
    for ph in phrases:
        b.notion(ph,'SP ⟶ SP',f'close <| lamT SP (fun _ => tt) fun _ => lift (.constAt (C0 + {c}) {tys})',doc)
    return c
def sset(mathlib,lean,st,expr,phrases,doc,needs=None,bind=None,arg='SP',argLean='Set α',nc=False):
    """a substructure of a subset or an element (`the submonoid generated by $A$`), as a set."""
    bind0,needs0,T,tys=ST[st]
    bind=bind or bind0; needs=needs or needs0
    n=wrname(lean)
    c=b.const(f'{arg} ⟶ SP',op(lean),n,needs,
      f'{"noncomputable " if nc else ""}abbrev {n} {bind} (a : {argLean}) : Set α := (({expr("a")}) : Set α)',mathlib)
    for ph in phrases:
        b.notion(ph,f'{arg} ⟶ SP',f'.constAt (C0 + {c}) {tys}',doc)
    return c

# filters
def fpred(mathlib,lean,bind,needs,args,body,mods,doc,tys=F1):
    """a predicate of a filter and further arguments: `∃ F : Filter α, F.sets = 𝒜 ∧ P F`.
    args: list of (lean name, lean type, Ty) after the filter; mods: list of (phrase, subject Ty, pred Tm, prenominal)."""
    n=wrname(lean)
    sig=''.join(f' ({a} : {t})' for a,t,_ in args)
    ty=' ⟶ '.join([SS]+[ty for _,_,ty in args]+['.prop'])
    c=b.const(ty,op(lean),n,needs,
      f'abbrev {n} {bind} (𝒜 : Set (Set α)){sig} : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ {body}',mathlib)
    for ph,sty,pred,pre in mods:
        b.mod(ph,sty,pred(c),doc,pre=pre)
    return c
def fadj(mathlib,lean,body,phrases,doc,pre=True,bind='{α : Type}',needs='[]'):
    return fpred(mathlib,lean,bind,needs,[],body,[(ph,SS,lambda c: f'close <| lamT {SS} (fun _ => tt) (k1 (C0 + {c}))',pre) for ph in phrases],doc)
def ftype(mathlib,lean,expr,phrases,doc,bind='{α : Type}',needs='[]'):
    """a filter on the whole type (`the cofinite filter on $X$`), by its sets: a notion of the type."""
    n=wrname(lean)
    c=b.const(SS,op(lean),n,needs,f'abbrev {n} {bind} : Set (Set α) := ({expr}).sets',mathlib)
    for ph in phrases:
        b.notion(ph,f'SP ⟶ {SS}',f'close <| lamT SP (fun _ => tt) fun _ => lift (.constAt (C0 + {c}) [P])',doc)
    return c

def fmapmod(mathlib,lean,bind,needs,body,phrase,subj,doc,args=(),tys=F2,extra_done=()):
    """a predicate of a filter on `X` and a map on `X` (the subject), with further arguments after the filter:
    the phrase names the further arguments first, then the filter (`… along $v$`)."""
    n=wrname(lean)
    sig=''.join(f' ({a} : {t})' for a,t,_ in args)
    subjL={'PQ':'α → β','P ⟶ .real':'α → ℝ'}[subj]
    ty=' ⟶ '.join([SS,f'({subj})']+[ty for _,_,ty in args]+['.prop'])
    c=b.const(ty,op(lean),n,needs,
      f'abbrev {n} {bind} (𝒜 : Set (Set α)) (u : {subjL}){sig} : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ {body}',mathlib)
    for d in extra_done: b.done.append(d)
    K='kk' if tys==F2 else 'k'
    lam=''.join(f'lamT ({ty}) (fun _ => tt) fun x{i} => ' for i,(_,_,ty) in enumerate(args))
    appargs=''.join(f' x{i}' for i in range(len(args)))
    core=f'app2 ({K} (C0 + {c})) a u'
    for i in range(len(args)): core=f'app ({core}) x{i}'
    b.mod(phrase,subj,f'close <| {lam}lamT {SS} (fun _ => tt) fun a => lamT ({subj}) (fun _ => tt) fun u => {core}',doc)
    return c
FAM='(P ⟶ Q ⟶ .par 2)'; FAMR='(P ⟶ Q ⟶ .real)'
def famconv(mathlib,lean,body,phrase,doc,extra=(),uniform=True,extra_bind='',extra_needs=''):
    """a family of maps `(f_i)_(i∈I)` from `X` to a uniform space `Y` (or to the real numbers), a limit map and a
    filter on `I`, and further arguments (subsets of `X`)"""
    for real in [False]:
        n=wrname(lean+('Real' if real else ''))
        Y='ℝ' if real else 'β'
        sig=''.join(f' ({a} : {t})' for a,t,_ in extra)
        bind=('{ι α : Type}' if real else '{ι α β : Type} [UniformSpace β]')+extra_bind
        needs='['+', '.join(x for x in ([] if real else ['cls 144 (.par 2)'])+([extra_needs] if extra_needs else []))+']'
        fam=FAMR if real else FAM; lim='(Q ⟶ .real)' if real else '(Q ⟶ .par 2)'
        ty=' ⟶ '.join([SS,fam,lim]+[t for _,_,t in extra]+['.prop'])
        c=b.const(ty,op(mathlib),n,needs,
          f'abbrev {n} {bind} (𝒜 : Set (Set ι)) (u : ι → α → {Y}) (f : α → {Y}){sig} : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ {body}',None if real else mathlib)
        lam=''.join(f'lamT ({t}) (fun _ => tt) fun x{i} => ' for i,(_,_,t) in enumerate(extra))
        core=f'app2 (app (lift (.constAt (C0 + {c}) {"[P, Q]" if real else F3})) a) u f'
        for i in range(len(extra)): core=f'app ({core}) x{i}'
        b.mod(phrase,fam,f'close <| lamT {lim} (fun _ => tt) fun f => lamT {SS} (fun _ => tt) fun a => {lam}lamT {fam} (fun _ => tt) fun u => {core}',doc)
BIND={'Subring':'Let $R$ be a ring','Subsemiring':'Let $R$ be a semiring','Subfield':'Let $K$ be a field',
 'Subsemigroup':'Let $M$ be a semigroup','AddSubsemigroup':'Let $M$ be an additive semigroup','NonUnitalSubring':'Let $R$ be a non-unital ring',
 'NonUnitalSubsemiring':'Let $R$ be a non-unital semiring','Subgroup':'Let $G$ be a group','AddSubgroup':'Let $G$ be an additive group',
 'Submonoid':'Let $M$ be a monoid','AddSubmonoid':'Let $M$ be an additive monoid','Ideal':'Let $R$ be a commutative ring',
 'LieSubalgebra':'Let $K$ be a field and let $L$ be a Lie algebra over $K$','StarSubalgebra':'Let $K$ be an rclike field, let $A$ be an algebra over $K$ with a star operation compatible with the scalars'}
LET={'Subring':'R','Subsemiring':'R','Subfield':'K','Subsemigroup':'M','AddSubsemigroup':'M','NonUnitalSubring':'R','NonUnitalSubsemiring':'R',
 'Subgroup':'G','AddSubgroup':'G','Submonoid':'M','AddSubmonoid':'M','Ideal':'R','LieSubalgebra':'L'}
ST['NonUnitalSubring']=('{α : Type} [NonUnitalRing α]','[cls 191]','NonUnitalSubring α',F1)
ST['NonUnitalSubsemiring']=('{α : Type} [NonUnitalSemiring α]','[cls 188]','NonUnitalSubsemiring α',F1)
GEN['NonUnitalSubring']='NonUnitalSubring.closure'; GEN['NonUnitalSubsemiring']='NonUnitalSubsemiring.closure'
def whole(mathlib,lean,st,expr,phrase,doc,claim_elem,proof,bind=None,needs=None,binder=None):
    stype(mathlib,lean,st,expr,[phrase],doc,bind=bind,needs=needs)
    L=re.match(r'Let \$(\w+)\$',binder).group(1) if binder else LET.get(st,'R')
    b.claim(lean.lower(),(binder or BIND[st])+rf'. Then ${claim_elem}$ lies in the {phrase.replace("$v$","$"+L+"$")}.',proof)
def gprop(mathlib,lean,st,body,phrases,doc,claim,proof,pre=True):
    spred(mathlib,lean,st,body,phrases,doc,pre=pre)
    b.claim(lean.lower(),claim,proof)





# ================================================================== checkpoint 5: category theory rows of wave 2, by uses after checkpoint 4
# (batch U's sorts as in checkpoint 4: categories are types with `Leanify.Types.SmallCategory`, functors
# `Leanify.Types.UFunctorOf C D`; relations of three types read at the categories of two maps that share one)
UF=b.K('Leanify.Types.UFunctorOf')
def FUN(a,c): return f'(.tapp (.tapp (.tcon (K0 + {UF})) ({a})) ({c}))'
SC='Leanify.Types.SmallCategory'
def CATS(*ts): return ', '.join(f'cls (SegA4.K0 + 3) ({t})' for t in ts)
def fadjF(mathlib,lean,body,phrases,doc,extra_bind='',extra_needs='',pre=False):
    """a property of a functor between two categories (with further classes of the two categories)"""
    n=wrname(lean)
    needs='['+CATS('P','Q')+(', '+extra_needs if extra_needs else '')+']'
    c=b.const(f'{FUN("P","Q")} ⟶ .prop',op(lean),n,needs,
      f'abbrev {n} {{C D : Type}} [{SC} C] [{SC} D]{extra_bind} (F : UFunctorOf C D) : Prop := {body}',mathlib)
    for ph in phrases:
        b.mod(ph,FUN('P','Q'),f'close <| lamT {FUN("P","Q")} (fun _ => tt) fun f => app (lift (.constAt (C0 + {c}) [P, Q])) f',doc,pre=pre)
    return c
def fnounF(mathlib,lean,body,sing,plural,doc,extra_bind='',extra_needs=''):
    """a noun of the functors between two categories with a property (`an isomorphism of categories`)"""
    n=wrname(lean)
    needs='['+CATS('P','Q')+(', '+extra_needs if extra_needs else '')+']'
    c=b.const(f'{FUN("P","Q")} ⟶ .prop',op(lean),n,needs,
      f'abbrev {n} {{C D : Type}} [{SC} C] [{SC} D]{extra_bind} (F : UFunctorOf C D) : Prop := {body}',mathlib)
    b.nouns.append(f'  {{ sing := phrase!"{sing}", plural := phrase!"{plural}", ty := {FUN("P","Q")}, pred := close <| lamT {FUN("P","Q")} (fun _ => tt) fun f => app (lift (.constAt (C0 + {c}) [P, Q])) f,\n    doc := "{doc}" }},')
    return c
ZM=' [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D]'; ZMN='cls (SegA4.K0 + 5) (P), cls (SegA4.K0 + 5) (Q)'

# ------------------------------------------------------------------ properties of a functor
fadjF('CategoryTheory.Limits.CreatesFiniteCoproducts','CreatesFiniteCoproducts','Nonempty (CategoryTheory.Limits.CreatesFiniteCoproducts F)',['creating finite coproducts'],
  'of a functor: it creates the colimits of every diagram on a finite discrete category, the finite coproducts (Mathlib `CategoryTheory.Limits.CreatesFiniteCoproducts`, some such structure)')
fadjF('CategoryTheory.Limits.ReflectsFiniteProducts','ReflectsFiniteProducts','CategoryTheory.Limits.ReflectsFiniteProducts F',['reflecting finite products'],
  'of a functor: a cone over a finite family of objects whose image is a product cone is one (Mathlib `CategoryTheory.Limits.ReflectsFiniteProducts`)')
fadjF('CategoryTheory.Limits.ReflectsFiniteCoproducts','ReflectsFiniteCoproducts','CategoryTheory.Limits.ReflectsFiniteCoproducts F',['reflecting finite coproducts'],
  'of a functor: a cocone over a finite family of objects whose image is a coproduct cocone is one (Mathlib `CategoryTheory.Limits.ReflectsFiniteCoproducts`)')
fadjF('CategoryTheory.Functor.ReflectsEffectiveEpis','ReflectsEffectiveEpis','F.ReflectsEffectiveEpis',['reflecting effective epimorphisms'],
  'of a functor: a morphism whose image is an effective epimorphism is one (Mathlib `CategoryTheory.Functor.ReflectsEffectiveEpis`)')
fadjF('CategoryTheory.Functor.PreservesFiniteEffectiveEpiFamilies','PreservesFiniteEffectiveEpiFamilies','F.PreservesFiniteEffectiveEpiFamilies',['preserving finite effective epimorphic families'],
  'of a functor: it takes every finite effective epimorphic family to one (Mathlib `CategoryTheory.Functor.PreservesFiniteEffectiveEpiFamilies`)')
fadjF('CategoryTheory.Functor.ReflectsFiniteEffectiveEpiFamilies','ReflectsFiniteEffectiveEpiFamilies','F.ReflectsFiniteEffectiveEpiFamilies',['reflecting finite effective epimorphic families'],
  'of a functor: a finite family of morphisms with a common target whose image is effective epimorphic is (Mathlib `CategoryTheory.Functor.ReflectsFiniteEffectiveEpiFamilies`)')
fadjF('CategoryTheory.Functor.PreservesProjectiveObjects','PreservesProjectiveObjects','F.PreservesProjectiveObjects',['preserving projective objects'],
  'of a functor: it takes projective objects to projective objects (Mathlib `CategoryTheory.Functor.PreservesProjectiveObjects`)')
fadjF('CategoryTheory.Functor.PreservesInjectiveObjects','PreservesInjectiveObjects','F.PreservesInjectiveObjects',['preserving injective objects'],
  'of a functor: it takes injective objects to injective objects (Mathlib `CategoryTheory.Functor.PreservesInjectiveObjects`)')
b.claim('createsfinitecoproducts',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor creating colimits. Then $F$ is creating finite coproducts.',
 'intros; rename_i h; obtain ⟨h⟩ := h; exact ⟨inferInstance⟩')
b.claim('reflectsfiniteproducts',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor reflecting limits. Then $F$ is reflecting finite products.','intros; infer_instance')
b.claim('reflectsfinitecoproducts',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor reflecting colimits. Then $F$ is reflecting finite coproducts.','intros; infer_instance')
b.claim('reflectseffepi',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor. If $F$ is an equivalence of categories, then $F$ is reflecting effective epimorphisms.','intros; infer_instance')
b.claim('presfineffepifam',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor preserving finite effective epimorphic families. Then $F$ is preserving effective epimorphisms.','intros; infer_instance')
b.claim('reflfineffepifam',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor reflecting finite effective epimorphic families. Then $F$ is reflecting effective epimorphisms.','intros; infer_instance')
b.claim('presprojective',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor. If $F$ is an equivalence of categories, then $F$ is preserving projective objects.','intros; infer_instance')
b.claim('presinjective',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be a functor preserving injective objects. Then $F$ is preserving injective objects.','intros; assumption')

# ------------------------------------------------------------------ isomorphisms of categories, exponential ideals (nouns of functors)
fnounF('CategoryTheory.Functor.IsIso','FunctorIsIso','F.IsIso','isomorphism of categories','isomorphisms of categories',
  'of a functor: full, faithful and bijective on objects, so that it has a strict inverse (Mathlib `CategoryTheory.Functor.IsIso`)')
fnounF('CategoryTheory.ExponentialIdeal','ExponentialIdeal','CategoryTheory.ExponentialIdeal F','exponential ideal','exponential ideals',
  'of a functor `i : D ⥤ C` into a cartesian monoidal closed category (the inclusion of a subcategory): for every object `B` in its essential image and every object `A`, the exponential `A ⟹ B` is in its essential image (Mathlib `CategoryTheory.ExponentialIdeal i`)',
  ' [CategoryTheory.CartesianMonoidalCategory D] [CategoryTheory.MonoidalClosed D]','cls (SegA4.K0 + 43) (Q), cls (SegA4.K0 + 37) (Q)')
b.claim('isocat',r'Let $C$ and $D$ be categories and let $F\colon C\to D$ be an isomorphism of categories. Then $F$ is an equivalence of categories.','intros; infer_instance')
b.claim('isocatid',r'Let $C$ be a category. Then the identity functor of $C$ is an isomorphism of categories.','intros; infer_instance')
b.claim('expideal',r'Let $C$ be a category, let $D$ be a cartesian monoidal closed category and let $F\colon C\to D$ be a functor. If $F$ is an exponential ideal, then $F$ is an exponential ideal.','intros; assumption')

# ------------------------------------------------------------------ preserving biproducts (categories with zero morphisms)
n='ZPreservesBinaryBiproductOf'
c=b.const(f'P ⟶ P ⟶ {FUN("P","Q")} ⟶ .prop',op('PreservesBinaryBiproduct'),n,'['+CATS('P','Q')+', '+ZMN+']',
  f'abbrev {n} {{C D : Type}} [{SC} C] [{SC} D]{ZM} (X Y : C) (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesBinaryBiproduct X Y F',
  'CategoryTheory.Limits.PreservesBinaryBiproduct')
b.mod('preserving the biproduct of $v$ and $v$',FUN('P','Q'),f'close <| lamT P (fun _ => tt) fun x => lamT P (fun _ => tt) fun y => lamT {FUN("P","Q")} (fun _ => tt) fun f => app (app (app (lift (.constAt (C0 + {c}) [P, Q])) x) y) f',
  'of a functor `F : C ⥤ D` between categories with zero morphisms and two objects `X`, `Y` of `C`: it preserves zero morphisms and takes every bilimit bicone over `X` and `Y` to a bilimit bicone over `F(X)` and `F(Y)` (Mathlib `CategoryTheory.Limits.PreservesBinaryBiproduct X Y F`, with `F` preserving zero morphisms)')
b.claim('presbinbiprod',r'Let $C$ and $D$ be preadditive categories, let $X,Y\in C$ and let $F\colon C\to D$ be a functor. If $F$ is preserving the biproduct of $X$ and $Y$, then $F$ is preserving zero morphisms.',
 'intros; rename_i h; obtain ⟨h, -⟩ := h; exact h')
# (a family of objects `f : J → C` and a functor `F : C ⥤ D`: read at `[J, C, D]`, a map and a functor one after the other)
n='ZPreservesBiproductOf'
c=b.const(f'(P ⟶ Q) ⟶ {FUN("Q",".par 2")} ⟶ .prop',op('PreservesBiproduct'),n,'['+CATS('Q','.par 2')+', cls (SegA4.K0 + 5) (Q), cls (SegA4.K0 + 5) (.par 2)]',
  f'abbrev {n} {{J C D : Type}} [{SC} C] [{SC} D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (f : J → C) (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesBiproduct f F',
  'CategoryTheory.Limits.PreservesBiproduct')
b.mod('preserving the biproduct of $v$',FUN('Q','.par 2'),f'close <| lamT (P ⟶ Q) (fun _ => tt) fun x => lamT {FUN("Q",".par 2")} (fun _ => tt) fun f => app (app (lift (.constAt (C0 + {c}) [P, Q, .par 2])) x) f',
  'of a functor `F : C ⥤ D` between categories with zero morphisms and a family `f : J → C` of objects: it preserves zero morphisms and takes every bilimit bicone over `f` to a bilimit bicone over `F ∘ f` (Mathlib `CategoryTheory.Limits.PreservesBiproduct f F`, with `F` preserving zero morphisms)')
b.claim('presbiprod',r'Let $J$ be a finite set, let $C$ and $D$ be preadditive categories, let $f\colon J\to C$ be a map and let $F\colon C\to D$ be a functor. If $F$ is additive, then $F$ is preserving the biproduct of $f$.',
 'intros; exact ⟨inferInstance, inferInstance⟩')

# ------------------------------------------------------------------ pointwise Kan extensions at an object (read at `[C, H, D]`: two functors from `C`)
for m,nm,ph,doc in [('CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt','HasPointwiseLeftKanExtensionAt','with a pointwise left kan extension along $v$ at $v$','the category of objects of `C` with a morphism from their image to `Y` has a colimit of `F`'),
                    ('CategoryTheory.Functor.HasPointwiseRightKanExtensionAt','HasPointwiseRightKanExtensionAt','with a pointwise right kan extension along $v$ at $v$','the category of objects of `C` with a morphism from `Y` to their image has a limit of `F`')]:
    n=wrname(nm)
    c=b.const(f'{FUN("P",".par 2")} ⟶ .par 2 ⟶ {FUN("P","Q")} ⟶ .prop',op(nm),n,'['+CATS('P','Q','.par 2')+']',
      f'abbrev {n} {{C D J : Type}} [{SC} C] [{SC} D] [{SC} J] (K : UFunctorOf C J) (Y : J) (F : UFunctorOf C D) : Prop := {m} K F Y',m)
    b.mod(ph,FUN('P','Q'),f'close <| lamT {FUN("P",".par 2")} (fun _ => tt) fun x => lamT (.par 2) (fun _ => tt) fun y => lamT {FUN("P","Q")} (fun _ => tt) fun f => app (app (app (lift (.constAt (C0 + {c}) [P, Q, .par 2])) x) y) f',
      f'of a functor `F : C ⥤ H`, a functor `L : C ⥤ D` and an object `Y` of `D`: {doc}, the value at `Y` of a pointwise Kan extension of `F` along `L` (Mathlib `{m} L F Y`)')
b.claim('pwleftkanat',r'Let $C$, $D$ and $H$ be categories, let $L\colon C\to D$ and $F\colon C\to H$ be functors and let $Y\in D$. If $F$ is with a pointwise left kan extension along $L$, then $F$ is with a pointwise left kan extension along $L$ at $Y$.',
 'intros; rename_i h; exact h _')
b.claim('pwrightkanat',r'Let $C$, $D$ and $H$ be categories, let $L\colon C\to D$ and $F\colon C\to H$ be functors and let $Y\in D$. If $F$ is with a pointwise right kan extension along $L$, then $F$ is with a pointwise right kan extension along $L$ at $Y$.',
 'intros; rename_i h; exact h _')

# ------------------------------------------------------------------ the tensor functors of a monoidal category (functors as values of notions)
MON=f'[{CATS("P")}, cls (SegA4.K0 + 7) (P)]'
for m,nm,ph,doc in [('CategoryTheory.MonoidalCategory.tensorLeft','TensorLeft','left tensor functor of $v$','the functor `X ⊗ -`'),
                    ('CategoryTheory.MonoidalCategory.tensorRight','TensorRight','right tensor functor of $v$','the functor `- ⊗ X`')]:
    n=wrname(nm)
    c=b.const(f'P ⟶ {FUN("P","P")}',op(nm),n,MON,
      f'abbrev {n} {{C : Type}} [{SC} C] [CategoryTheory.MonoidalCategory C] (X : C) : UFunctorOf C C := {m} X',m)
    b.notion(ph,f'P ⟶ {FUN("P","P")}',f'close <| lamT P (fun _ => tt) fun x => app (lift (.constAt (C0 + {c}) [P])) x',
      f'of an object `X` of a monoidal category `C`: {doc}, a functor `C ⥤ C` (Mathlib `{m} X`)')
for m,nm,ph,doc in [('CategoryTheory.MonoidalCategory.tensorUnitLeft','TensorUnitLeft','left unit tensor functor of $v$','the functor `𝟙_ C ⊗ -`'),
                    ('CategoryTheory.MonoidalCategory.tensorUnitRight','TensorUnitRight','right unit tensor functor of $v$','the functor `- ⊗ 𝟙_ C`')]:
    n=wrname(nm)
    c=b.const(f'SP ⟶ {FUN("P","P")}',op(nm),n,MON,
      f'abbrev {n} {{C : Type}} [{SC} C] [CategoryTheory.MonoidalCategory C] (_ : Set C) : UFunctorOf C C := {m} C',m)
    b.notion(ph,f'SP ⟶ {FUN("P","P")}',f'close <| lamT SP (fun _ => tt) fun x => app (lift (.constAt (C0 + {c}) [P])) x',
      f'of a monoidal category `C`, named as the set of its objects: {doc}, a functor `C ⥤ C` isomorphic to the identity by the unitors (Mathlib `{m} C`)')
b.claim('tensorleft',r'Let $C$ be a monoidal closed category and let $X\in C$. Then the left tensor functor of $X$ is a left adjoint.','intros; infer_instance')
b.claim('tensorright',r'Let $C$ be a preadditive monoidal category with additive tensor product and let $X\in C$. Then the right tensor functor of $X$ is additive.','intros; infer_instance')
b.claim('tensorunitleft',r'Let $C$ be a monoidal category. Then the left unit tensor functor of $C$ is faithful.',
 'intros; exact CategoryTheory.Functor.Faithful.of_iso (CategoryTheory.MonoidalCategory.leftUnitorNatIso _).symm')
b.claim('tensorunitright',r'Let $C$ be a monoidal category. Then the right unit tensor functor of $C$ is faithful.',
 'intros; exact CategoryTheory.Functor.Faithful.of_iso (CategoryTheory.MonoidalCategory.rightUnitorNatIso _).symm')

# the modules of the rows said here (the ledger's column 16), imported by the model where it does not already
_tm=open(R+'Leanify/Library/TypesModel/Base.lean',encoding='utf-8').read()
for _m in b.done:
    _mod=LEDGERMOD.get(_m,'')
    if _mod.startswith('Mathlib.') and 'import '+_mod+'\n' not in _tm and _mod not in b.imps: b.imps.append(_mod)

if SCR:
    # (a plain `lake env lean` cannot import a module without `.olean.private`: those are checked by the build)
    _P='/home/claude/leanify/.lake/packages/mathlib/.lake/build/lib/lean/'
    b.imps=[i for i in b.imps if os.path.exists(_P+i.replace('.','/')+'.olean.private')]
    open(OUT+'Scratch5.lean','w',newline='\n').write('import Leanify.Library.TypesModel\n'+''.join(f'import {i}\n' for i in b.imps)+
      '\n-- (in a namespace of its own: the model of a working copy that was built from this generator has them)\n'+
      'namespace Leanify.Types.ScratchZ5\n\n'+'\n'.join(b.wr)+'\n\nend Leanify.Types.ScratchZ5\n')
    print('Scratch5.lean:',len(b.wr),'wrappers')
    sys.exit(0)
json.dump(ROWS,open(OUT+'bZ5.rows.json','w',newline='\n'),ensure_ascii=False,indent=0)
b.write('bZ5')
