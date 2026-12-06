import TypeProducts.Article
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

The product of two types: pairs, components, and maps on and into a product.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeProducts.Proofs
open TypeProducts Leanify.Types

/-! The product of two types: Lean's `Prod`. -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ => rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ x y => ⟨(x, y), rfl, rfl⟩⟩

theorem proof2 : obligation2 :=
  ⟨True.intro, fun _ _ _ _ hf _ _ _ _ h => congrArg Prod.fst (hf h)⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ g x => ⟨(g x).2, rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ _ h => h 1 1⟩

theorem proof5 : obligation5 := ⟨True.intro, fun _ _ x h => ⟨x, h x⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ _ _ h => h.1⟩

theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ a _ b _ => dist_comm a b⟩

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ q => ⟨q.1, rfl⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, fun _ _ _ _ _ h => Quotient.sound h⟩

theorem proof10 : obligation10 :=
  ⟨True.intro, fun _ _ f s h => ⟨(s : _ × _).2, by rw [h s]; exact s.2⟩⟩

theorem defined0 : wellDefined0 := True.intro

theorem defined1 : wellDefined1 := True.intro

theorem proof11 : obligation11 := ⟨True.intro, fun _ _ h x y => h.2 x y⟩

theorem proof12 : obligation12 := ⟨True.intro, fun _ _ _ _ h => Prod.ext h.1 h.2⟩

theorem proof13 : obligation13 := ⟨True.intro, fun _ _ h x => h x 0⟩

theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ _ _ h s => by rw [h s]; exact s.2.1⟩

end TypeProducts.Proofs
