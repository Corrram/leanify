import GapUnblockJB735.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB735.Proofs
open GapUnblockJB735 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.m
  exact Metric.Sigma.dist_same (E := z.X) z.n z.x z.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.m
  simpa only [Nat.leRecOn_self] using Metric.inductiveLimitDist_eq_dist z.iso ⟨z.n, z.x⟩ ⟨z.n, z.y⟩ z.n (le_refl _) (le_refl _)⟩

end GapUnblockJB735.Proofs
