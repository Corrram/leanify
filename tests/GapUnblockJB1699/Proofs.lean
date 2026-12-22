import GapUnblockJB1699.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1699.Proofs
open GapUnblockJB1699 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_succ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((AlgebraicTopology.AlternatingFaceMapComplex.ε.app z.X).comm 1 0).symm.trans (CategoryTheory.Limits.zero_comp)⟩

end GapUnblockJB1699.Proofs
