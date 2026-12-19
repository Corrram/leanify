import GapUnblockJB369.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB369.Proofs
open GapUnblockJB369 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact (continuousMultilinearCurryFin0 ℝ E ℝ).norm_map p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact p.uncurry0_curry0⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p x
  exact congrArg p (Subsingleton.elim x 0)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  exact (continuousMultilinearCurryFin1 ℝ E ℝ).norm_map p⟩

end GapUnblockJB369.Proofs
