import GapUnblockJB62.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB62.Proofs
open GapUnblockJB62 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X P h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X P _
  exact TopCat.subpresheafToTypes.isSheaf P.2.2⟩

end GapUnblockJB62.Proofs
