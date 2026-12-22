import GapPairedCommaCompositionComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPairedCommaCompositionComparisons.Proofs
open GapPairedCommaCompositionComparisons Leanify.Types CategoryTheory

set_option maxHeartbeats 2000000 in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  exact ⟨(Comma.mapLeftComp S.R S.a S.b).hom_inv_id, (Comma.mapRightComp S.L S.g S.f).hom_inv_id⟩⟩

end GapPairedCommaCompositionComparisons.Proofs
