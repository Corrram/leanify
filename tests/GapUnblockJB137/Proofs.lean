import GapUnblockJB137.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB137.Proofs
open GapUnblockJB137 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ x c
  exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).apply_symm_apply c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ x c
  rfl⟩

end GapUnblockJB137.Proofs
