import GapUnblockJB1773.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1773.Proofs
open GapUnblockJB1773 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ((DiffeologicalSpace.giGenerateFrom z.X).choice_eq _ _).trans ((DiffeologicalSpace.giGenerateFrom z.X).l_u_eq z.d)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (DiffeologicalSpace.giGenerateFrom z.X).l_u_eq z.d⟩

end GapUnblockJB1773.Proofs
