import Leanify.Library.Core
import Leanify.Library.Build

/-! # Vocabulary: types with structure

A sentence binds a *type* with the classes of Mathlib that its noun names, and the elements
of the type are of it:

    Let $G$ be a group and let $g,h\in G$. Then $(gh)^{-1}=h^{-1}g^{-1}$.

is the statement `∀ (G : Type) [Group G] (g h : G), (g * h)⁻¹ = h⁻¹ * g⁻¹`, about every
group. The classes are found by Lean where the claim is stated (`Leanify.Translate`); the
table of classes below says, without Mathlib, which notation a type has.

* nouns of types: `set`, `monoid`, `group`, `abelian group`, `ring`, `commutative ring`,
  `field`, `topological space`, `metric space`; with the adjectives `nonempty`, `finite`,
  `infinite`, `compact`, `Hausdorff`, `connected`, `discrete`
  (`Let $X$ be a compact Hausdorff space`);
* elements and subsets: `$g\in G$`, `element of $G$`, `point of $X$`, `subset of $X$`,
  `open`/`closed`/`compact`/`dense subset of $X$`;
* notation on the elements: `gh`, `g^{-1}`, `g^n`, `1` in a monoid or a group; `x+y`, `x-y`,
  `-x`, `0` in a ring; `d(x,y)` in a metric space;
* adjectives of subsets of a space: `open`, `closed`, `compact`, `dense`; notions `closure of
  $A$`, `interior of $A$`;
* **structures that the article names**: `Let $\tau_1$ and $\tau_2$ be topologies on $X$`
  binds two variables of the type `TopologicalSpace X`. What is said then names the one it
  means: `$U$ is $\tau_1$-open`, `$U$ is open in $\tau_1$`, `$\tau_1$ is finer than $\tau_2$`,
  `the closure of $A$ in $\tau_1$`. A topology that a noun binds with the type
  (`Let $X$ be a topological space`) has no name, and `$U$ is open` is about it.

The Lean meanings are in `Leanify/Library/TypesModel.lean`: Mathlib's own notions, each
with the classes it needs. -/

namespace Leanify.Types
open Build Core

/-- The type that an entry is written for. -/
abbrev P : Ty := .par 0
/-- Sets of its elements. -/
abbrev SP : Ty := P ⟶ .prop

/-- The classes, in the order of their indices. -/
def classes : List TyCon := [
  { name := w!"multiplication", lean := w!"Mul" },                                                       -- 0
  { name := w!"one", lean := w!"One", numerals := [1] },                                                 -- 1
  { name := w!"inverse", lean := w!"Inv" },                                                              -- 2
  { name := w!"monoid", lean := w!"Monoid", gives := [0, 1] },                                           -- 3
  { name := w!"group", lean := w!"Group", gives := [3, 2] },                                             -- 4
  { name := w!"abelian group", lean := w!"CommGroup", gives := [4] },                                    -- 5
  { name := w!"addition", lean := w!"Add" },                                                             -- 6
  { name := w!"zero", lean := w!"Zero", numerals := [0] },                                               -- 7
  { name := w!"negation", lean := w!"Neg" },                                                             -- 8
  { name := w!"subtraction", lean := w!"Sub" },                                                          -- 9
  { name := w!"ring", lean := w!"Ring", gives := [3, 6, 7, 8, 9, 23] },                                  -- 10
  { name := w!"commutative ring", lean := w!"CommRing", gives := [10] },                                 -- 11
  { name := w!"field", lean := w!"Field", gives := [11, 2] },                                            -- 12
  { name := w!"topological space", lean := w!"TopologicalSpace" },                                       -- 13
  { name := w!"distance", lean := w!"Dist" },                                                            -- 14
  { name := w!"metric space", lean := w!"MetricSpace", gives := [13, 14] },                              -- 15
  { name := w!"compact", lean := w!"CompactSpace", needs := [13], prop := true },                        -- 16
  { name := w!"Hausdorff", lean := w!"T2Space", needs := [13], prop := true },                           -- 17
  { name := w!"connected", lean := w!"ConnectedSpace", needs := [13], prop := true },                    -- 18
  { name := w!"discrete", lean := w!"DiscreteTopology", needs := [13], prop := true },                   -- 19
  { name := w!"nonempty", lean := w!"Nonempty", prop := true },                                          -- 20
  { name := w!"finite", lean := w!"Finite", prop := true },                                              -- 21
  { name := w!"infinite", lean := w!"Infinite", prop := true },                                          -- 22
  { name := w!"numerals", lean := w!"NatCast", numerals := [2] }]                                        -- 23

/-- The class `c` at the type `t`. -/
def cls (c : Nat) (t : Ty := P) : Ty := .tapp (.tcon c) t
/-- The topologies on the type. -/
abbrev TOP : Ty := cls 13

/-- The constants, in the order of their indices: `(type, TeX name, Lean name, the classes
it needs)`. Each is written for every type `par 0` with those classes. -/
def table : List (Ty × Codes × Codes × List Ty) := [
  (P ⟶ P ⟶ P, w!"\\cdot", w!"Leanify.Types.mul", [cls 0]),                                   -- 0
  (P ⟶ P, w!"#^{-1}", w!"Leanify.Types.inv", [cls 2]),                                        -- 1
  (P ⟶ .real ⟶ P, w!"^", w!"Leanify.Types.npow", [cls 3]),                                    -- 2
  (P ⟶ P ⟶ P, w!"+", w!"Leanify.Types.add", [cls 6]),                                        -- 3
  (P ⟶ P, w!"-", w!"Leanify.Types.neg", [cls 8]),                                             -- 4
  (P ⟶ P ⟶ P, w!"-", w!"Leanify.Types.sub", [cls 9]),                                        -- 5
  (SP ⟶ .prop, w!"\\operatorname{Open}", w!"IsOpen", [cls 13]),                               -- 6
  (SP ⟶ .prop, w!"\\operatorname{Closed}", w!"IsClosed", [cls 13]),                           -- 7
  (SP ⟶ .prop, w!"\\operatorname{Compact}", w!"IsCompact", [cls 13]),                         -- 8
  (SP ⟶ .prop, w!"\\operatorname{Dense}", w!"Dense", [cls 13]),                               -- 9
  (SP ⟶ SP, w!"\\operatorname{cl}", w!"closure", [cls 13]),                                   -- 10
  (SP ⟶ SP, w!"\\operatorname{int}", w!"interior", [cls 13]),                                 -- 11
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Open}_{#1}(#2)", w!"Leanify.Types.IsOpenIn", []),       -- 12
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Closed}_{#1}(#2)", w!"Leanify.Types.IsClosedIn", []),   -- 13
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Compact}_{#1}(#2)", w!"Leanify.Types.IsCompactIn", []), -- 14
  (TOP ⟶ SP ⟶ .prop, w!"\\operatorname{Dense}_{#1}(#2)", w!"Leanify.Types.DenseIn", []),       -- 15
  (TOP ⟶ SP ⟶ SP, w!"\\operatorname{cl}_{#1}(#2)", w!"Leanify.Types.closureIn", []),           -- 16
  (TOP ⟶ SP ⟶ SP, w!"\\operatorname{int}_{#1}(#2)", w!"Leanify.Types.interiorIn", []),         -- 17
  (TOP ⟶ TOP ⟶ .prop, w!"#1\\le #2", w!"Leanify.Types.Finer", []),                             -- 18
  (TOP ⟶ .prop, w!"\\operatorname{T_2}", w!"Leanify.Types.HausdorffIn", []),                   -- 19
  (TOP ⟶ .prop, w!"\\operatorname{CompactSpace}", w!"Leanify.Types.CompactIn", []),            -- 20
  (TOP ⟶ .prop, w!"\\operatorname{ConnectedSpace}", w!"Leanify.Types.ConnectedIn", []),        -- 21
  (TOP ⟶ .prop, w!"\\operatorname{Discrete}", w!"Leanify.Types.DiscreteIn", []),               -- 22
  (P ⟶ P ⟶ .real, w!"d(#1,#2)", w!"Leanify.Types.dist", [cls 14])]                            -- 23

/-- The `i`-th constant at the type of the entry. -/
def k (i : Nat) : B := lift (.constAt i [P])
def k1 (i : Nat) (a : B) : B := app (k i) a
def k2 (i : Nat) (a b : B) : B := app2 (k i) a b

/-- A noun of types: the type has the classes `cs`. -/
def kind (sing plural : Phrase) (cs : List Nat) (doc : String) : Noun :=
  { sing, plural, ty := .kind 0, doc,
    pred := .lam (.kind 0) .tt (cs.foldr (fun c acc => Tm.mkAnd (.inst (cls c)) acc) .tt) }
/-- An adjective of such a noun: the type has the class `c` too. -/
def kindAdj (p : Phrase) (c : Nat) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := .kind 0, doc, pred := .lam (.kind 0) .tt (.inst (cls c)) }

/-- A property of a set of elements. -/
def setP (body : B → B) : Tm := close <| lamT SP (fun _ => tt) body
/-- A property of a set and a structure that the article names (`P τ U`, the structure first,
as a modifier takes its variables). -/
def inP (body : B → B → B) : Tm := close <| lamT TOP (fun _ => tt) fun τ => lamT SP (fun _ => tt) fun u => body τ u
def preS (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := SP, pred := setP body, doc }
def preIn (p : Phrase) (body : B → B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := SP, pred := inP body, doc }
def postIn (p : Phrase) (body : B → B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := SP, pred := inP body, doc }
/-- A property of a topology that the article names. -/
def adjT (p : Phrase) (body : B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := true, ty := TOP, doc, pred := close <| lamT TOP (fun _ => tt) body }
/-- A comparison of the topology (the subject) with another (`P σ τ`, the other first). -/
def cmpT (p : Phrase) (body : B → B → B) (doc : String) : Modifier :=
  { phrase := p, prenominal := false, ty := TOP, doc,
    pred := close <| lamT TOP (fun _ => tt) fun σ => lamT TOP (fun _ => tt) fun τ => body τ σ }

/-- The elements of a set (`x ∈ A`), as the relation of a noun with its complement. -/
def elemOf : Tm := close <| lamT SP (fun _ => tt) fun a => lamT P (fun _ => tt) fun x => app a x
/-- The subsets of a set. -/
def subOf : Tm := close <| lamT SP (fun _ => tt) fun a => lamT SP (fun _ => tt) fun b =>
  allT P fun x => imp (app b x) (app a x)
/-- The whole type as the set a structure is on: every element is in it. -/
def onAll : Tm := close <| lamT SP (fun _ => tt) fun a => lamT TOP (fun _ => tt) fun _ => allT P fun x => app a x

def subsetNoun (sing plural : Phrase) (body : B → B) (doc : String) : Noun :=
  { sing, plural, ty := SP, pred := setP body, arg := some ([w!"of"], SP, subOf), doc }

def vocab : Vocab where
  consts := table.map (·.1)
  constNames := table.map (·.2.1)
  constLean := table.map (·.2.2.1)
  constNeeds := (table.zipIdx.filter fun (e, _) => !e.2.2.2.isEmpty).map fun (e, i) => (i, e.2.2.2)
  modules := [w!"Leanify.Library.TypesModel"]
  tycons := classes
  generic := {
    kinds := [
      kind phrase!"set" phrase!"sets" [] "a type (Lean `Type`)",
      kind phrase!"monoid" phrase!"monoids" [3] "(Mathlib `Monoid`)",
      kind phrase!"group" phrase!"groups" [4] "(Mathlib `Group`)",
      kind phrase!"abelian group" phrase!"abelian groups" [5] "(Mathlib `CommGroup`)",
      kind phrase!"commutative group" phrase!"commutative groups" [5] "(Mathlib `CommGroup`)",
      kind phrase!"ring" phrase!"rings" [10] "with a `1` (Mathlib `Ring`)",
      kind phrase!"commutative ring" phrase!"commutative rings" [11] "(Mathlib `CommRing`)",
      kind phrase!"field" phrase!"fields" [12] "(Mathlib `Field`)",
      kind phrase!"topological space" phrase!"topological spaces" [13] "(Mathlib `TopologicalSpace`)",
      kind phrase!"space" phrase!"spaces" [13] "a topological space, after an adjective of one: `compact Hausdorff space`",
      kind phrase!"metric space" phrase!"metric spaces" [15] "(Mathlib `MetricSpace`)"]
    kindMods := [
      kindAdj phrase!"nonempty" 20 "(Mathlib `Nonempty`)",
      kindAdj phrase!"non-empty" 20 "(Mathlib `Nonempty`)",
      kindAdj phrase!"finite" 21 "(Mathlib `Finite`)",
      kindAdj phrase!"infinite" 22 "(Mathlib `Infinite`)",
      kindAdj phrase!"compact" 16 "(Mathlib `CompactSpace`)",
      kindAdj phrase!"hausdorff" 17 "(Mathlib `T2Space`)",
      kindAdj phrase!"connected" 18 "(Mathlib `ConnectedSpace`)",
      kindAdj phrase!"discrete" 19 "(Mathlib `DiscreteTopology`)"]
    nouns := [
      { sing := phrase!"element", plural := phrase!"elements", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt),
        arg := some ([w!"of"], SP, elemOf), doc := "an element of a type that a sentence binds, or of a set of them: `g ∈ G`" },
      { sing := phrase!"point", plural := phrase!"points", ty := P, pred := close (lamT P (fun _ => tt) fun _ => tt),
        arg := some ([w!"of", w!"in"], SP, elemOf), doc := "a point of a space, or of a subset of it: `x ∈ X`" },
      subsetNoun phrase!"subset" phrase!"subsets" (fun _ => tt) "a set of elements of the type",
      subsetNoun phrase!"open subset" phrase!"open subsets" (k1 6) "(Mathlib `IsOpen`)",
      subsetNoun phrase!"closed subset" phrase!"closed subsets" (k1 7) "(Mathlib `IsClosed`)",
      subsetNoun phrase!"compact subset" phrase!"compact subsets" (k1 8) "(Mathlib `IsCompact`)",
      subsetNoun phrase!"dense subset" phrase!"dense subsets" (k1 9) "(Mathlib `Dense`)",
      { sing := phrase!"topology", plural := phrase!"topologies", ty := TOP, pred := close (lamT TOP (fun _ => tt) fun _ => tt),
        arg := some ([w!"on"], SP, onAll), needsArg := true,
        doc := "a topology on a type that a sentence binds, as a variable: `Let $\\tau$ be a topology on $X$` (Mathlib `τ : TopologicalSpace X`)" }]
    mods := [
      preS phrase!"open" (k1 6) "in the topology that the type was bound with (Mathlib `IsOpen`)",
      preS phrase!"closed" (k1 7) "(Mathlib `IsClosed`)",
      preS phrase!"compact" (k1 8) "(Mathlib `IsCompact`)",
      preS phrase!"dense" (k1 9) "(Mathlib `Dense`)",
      preIn phrase!"$v$-open" (k2 12) "open in the topology `τ` that the article names (Mathlib `IsOpen[τ]`)",
      preIn phrase!"$v$-closed" (k2 13) "(Mathlib `IsClosed[τ]`)",
      preIn phrase!"$v$-compact" (k2 14) "(Mathlib `@IsCompact _ τ`)",
      preIn phrase!"$v$-dense" (k2 15) "(Mathlib `@Dense _ τ`)",
      postIn phrase!"open in $v$" (k2 12) "(Mathlib `IsOpen[τ]`)",
      postIn phrase!"closed in $v$" (k2 13) "(Mathlib `IsClosed[τ]`)",
      postIn phrase!"compact in $v$" (k2 14) "(Mathlib `@IsCompact _ τ`)",
      postIn phrase!"dense in $v$" (k2 15) "(Mathlib `@Dense _ τ`)",
      cmpT phrase!"finer than $v$" (k2 18) "every `σ`-open set is `τ`-open (Mathlib `τ ≤ σ`)",
      cmpT phrase!"coarser than $v$" (fun τ σ => k2 18 σ τ) "every `τ`-open set is `σ`-open (Mathlib `σ ≤ τ`)",
      adjT phrase!"hausdorff" (k1 19) "(Mathlib `@T2Space _ τ`)",
      adjT phrase!"compact" (k1 20) "(Mathlib `@CompactSpace _ τ`)",
      adjT phrase!"connected" (k1 21) "(Mathlib `@ConnectedSpace _ τ`)",
      adjT phrase!"discrete" (k1 22) "(Mathlib `@DiscreteTopology _ τ`)"]
    notions := [
      { name := phrase!"closure of $v$", ty := SP ⟶ SP, value := .constAt 10 [P], doc := "(Mathlib `closure`)" },
      { name := phrase!"interior of $v$", ty := SP ⟶ SP, value := .constAt 11 [P], doc := "(Mathlib `interior`)" },
      { name := phrase!"closure of $v$ in $v$", ty := SP ⟶ TOP ⟶ SP, doc := "in a topology that the article names (Mathlib `@closure _ τ`)",
        value := close <| lamT SP (fun _ => tt) fun a => lamT TOP (fun _ => tt) fun τ => k2 16 τ a },
      { name := phrase!"interior of $v$ in $v$", ty := SP ⟶ TOP ⟶ SP, doc := "(Mathlib `@interior _ τ`)",
        value := close <| lamT SP (fun _ => tt) fun a => lamT TOP (fun _ => tt) fun τ => k2 17 τ a }]
    methods := [
      { ty := P, op := .mul, const := 0, doc := "`x y` in a type with a multiplication (Mathlib `x * y`)" },
      { ty := P, op := .inv, const := 1, doc := "`x^{-1}` in a type with an inverse (Mathlib `x⁻¹`)" },
      { ty := P, op := .pow, const := 2, doc := "`x^n` for a natural number `n` in a monoid (Mathlib `x ^ n`)",
        dom := some (close <| lamT P (fun _ => tt) fun _ => lamR fun n => isNat n) },
      { ty := P, op := .add, const := 3, doc := "`x + y` in a type with an addition" },
      { ty := P, op := .neg, const := 4, doc := "`-x`" },
      { ty := P, op := .sub, const := 5, doc := "`x - y`" },
      { ty := P, op := .fn w!"d", const := 23, doc := "`d(x,y)`, the distance of a metric space (Mathlib `dist x y`)" }] }

end Leanify.Types
