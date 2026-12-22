import GapUnblockJB1645.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1645.Proofs
open GapUnblockJB1645 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (z.h.eq_inf z.i z.j).trans ((inf_comm _ _).trans (z.h.eq_inf z.j z.i).symm)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.h.iSup_eq⟩

end GapUnblockJB1645.Proofs
