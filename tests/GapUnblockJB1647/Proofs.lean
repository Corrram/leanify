import GapUnblockJB1647.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1647.Proofs
open GapUnblockJB1647 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact CategoryTheory.Limits.coequalizer.hom_ext (CategoryTheory.Limits.coequalizer.π_desc _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact fun _ h => CategoryTheory.Limits.coequalizer.hom_ext h⟩

end GapUnblockJB1647.Proofs
