import GapUnblockJB352.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB352.Proofs
open GapUnblockJB352 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ b
  exact (JBOrthoFromSpanOf b).2.orthonormal.linearIndependent⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ b
  exact (JBOrthoFromTotalOf b).2.orthonormal.linearIndependent⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ _ b
  exact (JBHilbertFromDenseOf b).2.orthonormal.linearIndependent⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ _ b
  exact (JBHilbertFromTotalOf b).2.orthonormal.linearIndependent⟩

end GapUnblockJB352.Proofs
