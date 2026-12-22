import GapBinaryCofanFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBinaryCofanFactorizations.Proofs
open GapBinaryCofanFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact Limits.BinaryCofan.IsColimit.inl_desc S.h S.f S.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  exact Limits.BinaryCofan.IsColimit.inr_desc S.h S.f S.g⟩

end GapBinaryCofanFactorizations.Proofs
