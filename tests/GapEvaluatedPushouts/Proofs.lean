import GapEvaluatedPushouts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEvaluatedPushouts.Proofs
open GapEvaluatedPushouts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c p S
  exact CategoryTheory.Limits.inl_comp_pushoutObjIso_inv S.f S.g S.d⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c p S
  exact CategoryTheory.Limits.inr_comp_pushoutObjIso_inv S.f S.g S.d⟩

end GapEvaluatedPushouts.Proofs
