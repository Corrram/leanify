import GapUnblockJB681.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB681.Proofs
open GapUnblockJB681 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact MeasureTheory.lmarginal_empty (X := fun _ : ℕ => X) z.μ z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.sf
  exact congrFun (MeasureTheory.lmarginal_union (X := fun _ : ℕ => X) z.μ z.f z.meas z.disj) z.x⟩

end GapUnblockJB681.Proofs
