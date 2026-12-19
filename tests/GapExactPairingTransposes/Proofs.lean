import GapExactPairingTransposes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExactPairingTransposes.Proofs
open GapExactPairingTransposes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m S
  let _ := S.p
  exact (CategoryTheory.tensorLeftHomEquiv S.X S.Y S.D S.Z).symm_apply_apply S.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m S
  let _ := S.p
  exact (CategoryTheory.tensorRightHomEquiv S.X S.Y S.D S.Z).symm_apply_apply S.f⟩

end GapExactPairingTransposes.Proofs
