import GapUnblockJB1769.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1769.Proofs
open GapUnblockJB1769 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ((AffineSubspace.gi ℝ E E).choice_eq _ _).trans ((AffineSubspace.gi ℝ E E).l_u_eq z.A)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ((AffineSubspace.gciMapComap z.h).choice_eq _ _).trans ((AffineSubspace.gciMapComap z.h).u_l_eq z.A)⟩

end GapUnblockJB1769.Proofs
