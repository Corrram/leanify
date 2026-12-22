import GapBicategoryModels.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryModels.Proofs
open GapBicategoryModels Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i R
  exact ⟨R.2.2.id₁⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  rw [h]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  rw [h]⟩

end GapBicategoryModels.Proofs
