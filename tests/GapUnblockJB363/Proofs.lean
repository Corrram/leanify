import GapUnblockJB363.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB363.Proofs
open GapUnblockJB363 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  rw [← p.dual.coe_basis]
  exact p.dual.basis.linearIndependent⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact congrArg (Sigma.mk p.1) (p.1.dual.lc_coeffs p.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact congrArg (Sigma.mk p.1) (p.1.dual.coeffs_lc p.2)⟩

end GapUnblockJB363.Proofs
