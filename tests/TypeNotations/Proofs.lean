import TypeNotations.Article
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Proofs of the claims of `article.tex`

Operations, relations and notation that the article defines, and variables and notations of the running text.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeNotations.Proofs
open TypeNotations Leanify.Types

theorem sameValue {X Y : Type} (f : X → Y) : Equivalence (fun x y : X => f x = f y) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-! Operations, relations and notation of the article. -/

theorem defined0 : wellDefined0 := True.intro

theorem defined1 : wellDefined1 := True.intro

theorem defined2 : wellDefined2 := True.intro

theorem defined3 : wellDefined3 := True.intro

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ h x y z w => by rw [h, h]⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ e he u hu => ((hu e).2).symm.trans (he u).1⟩

theorem proof2 : obligation2 := ⟨True.intro, fun _ _ hc e he x => ⟨he x, (hc x e).trans (he x)⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ h x => h x x x⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ h g => (h 1 g).trans (mul_one g)⟩

theorem proof5 : obligation5 := ⟨True.intro, fun _ _ _ h a ha => h _ (h a ha a ha) a ha⟩

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ h _ _ => h _ _⟩

theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ h x y => h (x, y)⟩

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ _ _ => rfl⟩

theorem proof9 : obligation9 := ⟨True.intro, fun _ _ _ _ _ => rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, fun _ _ h _ _ _ hxy => h _ _ _ hxy.1 hxy.2⟩

theorem proof11 : obligation11 := ⟨True.intro, fun _ _ q => Quot.exists_rep q⟩

theorem proof12 : obligation12 := ⟨True.intro, fun _ _ f => sameValue f⟩

theorem proof13 : obligation13 := ⟨True.intro, fun _ _ _ => rfl⟩

theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ _ => rfl⟩

theorem proof15 : obligation15 := ⟨True.intro, fun _ _ _ _ => rfl⟩

theorem proof16 : obligation16 := ⟨True.intro, fun _ _ _ h => (congrArg _ h).trans h⟩

theorem proof17 : obligation17 := ⟨True.intro, fun _ _ _ _ h => (congrArg _ h).trans h⟩

end TypeNotations.Proofs
