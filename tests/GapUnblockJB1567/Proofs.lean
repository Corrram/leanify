import GapUnblockJB1567.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1567.Proofs
open GapUnblockJB1567 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.comp
  let _ := z.t2
  exact (ContinuousMap.idealOpensGI E ℝ).choice_eq _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.comp
  let _ := z.t2
  exact (ContinuousMap.idealOpensGI E ℝ).le_l_u _⟩

end GapUnblockJB1567.Proofs
