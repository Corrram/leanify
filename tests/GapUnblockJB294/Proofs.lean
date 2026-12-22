import GapUnblockJB294.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB294.Proofs
open GapUnblockJB294 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D
  exact ⟨D.isLimit⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro D
  exact ⟨⟨D.cone,D.isLimit⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro D
  exact inferInstanceAs (CategoryTheory.Limits.HasLimit ((JBSkeletalTowerOf D).comp FintypeCat.toProfinite.{0}))⟩

end GapUnblockJB294.Proofs
