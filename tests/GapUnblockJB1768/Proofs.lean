import GapUnblockJB1768.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1768.Proofs
open GapUnblockJB1768 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg z.v (((Submodule.gi ℝ E).choice_eq _ _).trans ((Submodule.gi ℝ E).l_u_eq z.V))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ((Submodule.gi ℝ E).choice_eq _ _).trans ((Submodule.gi ℝ E).l_u_eq z.V)⟩

end GapUnblockJB1768.Proofs
