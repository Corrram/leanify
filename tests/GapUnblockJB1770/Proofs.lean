import GapUnblockJB1770.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1770.Proofs
open GapUnblockJB1770 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg z.v (((Projectivization.Subspace.gi (K := ℝ) (V := E)).choice_eq _ _).trans ((Projectivization.Subspace.gi (K := ℝ) (V := E)).l_u_eq z.S))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ((Projectivization.Subspace.gi (K := ℝ) (V := E)).choice_eq _ _).trans ((Projectivization.Subspace.gi (K := ℝ) (V := E)).l_u_eq z.S)⟩

end GapUnblockJB1770.Proofs
