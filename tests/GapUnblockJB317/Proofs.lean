import GapUnblockJB317.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB317.Proofs
open GapUnblockJB317 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ _
  exact ⟨InnerProductSpace.toDual ℝ E⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ F
  exact ⟨0,F.2.toSubmodule.zero_mem⟩⟩

end GapUnblockJB317.Proofs
