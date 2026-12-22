import GapUnblockJB449.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB449.Proofs
open GapUnblockJB449 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro g
  exact ⟨Matrix.IsParabolic.of_neg, Matrix.IsParabolic.neg⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro g
  exact Matrix.isHyperbolic_neg_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro g
  exact Matrix.isElliptic_neg_iff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro g
  exact Matrix.GeneralLinearGroup.fixpointPolynomial_eq_zero_iff⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro t
  rfl⟩

end GapUnblockJB449.Proofs
