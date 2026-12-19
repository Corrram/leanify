import GapUnblockJB854.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB854.Proofs
open GapUnblockJB854 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact CliffordAlgebraComplex.toComplex_ofComplex _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  exact CliffordAlgebraComplex.toComplex_ι _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ z
  exact AlgEquiv.apply_symm_apply _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ z
  exact CliffordAlgebraDualNumber.equiv_ι _⟩

end GapUnblockJB854.Proofs
