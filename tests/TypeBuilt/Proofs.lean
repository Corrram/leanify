import TypeBuilt.Article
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

The structures that a built type has from its types: a subgroup is a group, a product of groups a group, a structure named with its symbols.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeBuilt.Proofs
open TypeBuilt Leanify.Types

/-! The structures that a built type has from its types: Mathlib's lemmas about subgroups,
subspaces and products. -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ _ ⟨φ, hφ⟩ a b => by
  subst hφ; exact congrArg Subtype.val (φ.map_mul a b)⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ _ ⟨φ, hφ⟩ => by subst hφ; exact φ.map_one⟩

theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ _ ⟨φ, hφ⟩ => by subst hφ; exact φ.map_zero⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ _ _ _ hf g hg => by
  have : g = fun a => _ := funext hg
  rw [this]; exact hf.comp continuous_subtype_val⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ hf a b => hf.dist_eq a b⟩

theorem proof5 : obligation5 := ⟨True.intro, fun G _ H _ _ hf => ⟨MonoidHom.fst G H, (funext hf).symm⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ _ p q => mul_comm p q⟩

theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ _ p => add_zero p⟩

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ _ f hf => by
  have : f = Prod.fst := funext hf
  rw [this]; exact continuous_fst⟩

/-! A structure named with its symbols, and a relation that is an order. -/

theorem proof9 : obligation9 := ⟨True.intro, fun _ _ x y z => mul_assoc x y z⟩

theorem proof10 : obligation10 := ⟨True.intro, fun _ _ _ _ _ ⟨φ, hφ⟩ x y => by subst hφ; exact φ.map_mul x y⟩

theorem proof11 : obligation11 := ⟨True.intro, fun _ _ a b c => mul_add a b c⟩

theorem proof12 : obligation12 := ⟨True.intro, fun _ _ _ _ _ h => le_trans h.1 h.2⟩

theorem proof13 : obligation13 := ⟨True.intro, fun _ _ h x y hxy => h.antisymm x y hxy.1 hxy.2⟩

theorem proof14 : obligation14 := ⟨True.intro, fun _ _ h => { refl := h.1, trans := h.2 }⟩

/-! A set that a result defines under a hypothesis of the result: the hypothesis is what
makes a claim about the set meaningful. -/

theorem defined0 : wellDefined0 := True.intro

theorem proof15 : obligation15 :=
  ⟨fun _ _ _ h _ => ⟨h, fun _ _ => ⟨h, fun _ => h⟩⟩, fun _ _ _ h _ _ _ _ => h _⟩

end TypeBuilt.Proofs
