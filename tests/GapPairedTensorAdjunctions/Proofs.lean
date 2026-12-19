import GapPairedTensorAdjunctions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPairedTensorAdjunctions.Proofs
open GapPairedTensorAdjunctions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  let _ := A.p
  exact ((CategoryTheory.tensorLeftAdjunction A.Y A.Z).homEquiv A.X A.W).symm_apply_apply A.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  let _ := A.p
  exact ((CategoryTheory.tensorRightAdjunction A.Y A.Z).homEquiv A.X A.W).symm_apply_apply A.f⟩

end GapPairedTensorAdjunctions.Proofs
