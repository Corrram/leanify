import GapUnblockJB1857.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1857.Proofs
open GapUnblockJB1857 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ((OrderIso.sumLexIicIoi z.c).apply_symm_apply _).trans ((RelIso.sumLexComplRight (· < ·) z.c).apply_symm_apply _).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (RelIso.sumLexComplRight (· < ·) z.c).apply_symm_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact (OrderIso.sumLexIicIoi z.c).symm.le_iff_le⟩

end GapUnblockJB1857.Proofs
