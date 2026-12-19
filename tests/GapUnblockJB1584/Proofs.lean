import GapUnblockJB1584.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1584.Proofs
open GapUnblockJB1584 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.r (CategoryTheory.congr_fun (z.F.map_comp (CategoryTheory.homOfLE z.h).op (CategoryTheory.homOfLE z.k).op).symm z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.fl.epi _⟩

end GapUnblockJB1584.Proofs
