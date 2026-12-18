import GapUnblockJB332.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB332.Proofs
open GapUnblockJB332 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p h
  exact SSet.S.toN_eq_iff.mpr (p.2.2.subcomplex_toN.trans h.symm)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p h
  exact p.2.2.subcomplex_toN.symm.trans (SSet.S.toN_eq_iff.mp h)⟩

end GapUnblockJB332.Proofs
