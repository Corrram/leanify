import GapSymmetricSpans.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSymmetricSpans.Proofs
open GapSymmetricSpans Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.2.2.2.2.2.down
  exact ⟨CategoryTheory.Limits.pullbackSymmetry_hom_comp_fst _ _, CategoryTheory.Limits.pullbackSymmetry_hom_comp_snd _ _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.2.2.2.2.2.down
  exact ⟨CategoryTheory.Limits.inl_comp_pushoutSymmetry_hom _ _, CategoryTheory.Limits.inr_comp_pushoutSymmetry_hom _ _⟩⟩

end GapSymmetricSpans.Proofs
