import GapCategoryTransfers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoryTransfers.Proofs
open GapCategoryTransfers Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c X
  change CategoryTheory.IsIso (CategoryTheory.CategoryStruct.id X)
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  exact A.t.mono_from A.truth⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A t X Y f
  exact t.naturality f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A
  exact ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro A
  exact Equiv.symm_apply_apply _ _⟩

end GapCategoryTransfers.Proofs
