import GapUnblockJB1417.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1417.Proofs
open GapUnblockJB1417 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fd
  exact z.h.diagonalization.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fd
  exact (z.h.diagonalization_symm_apply (z.h.diagonalization z.x)).symm.trans (z.h.diagonalization.symm_apply_apply _)⟩

end GapUnblockJB1417.Proofs
