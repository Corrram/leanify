import GapUnblockJB102.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB102.Proofs
open GapUnblockJB102 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X S rfl
  exact S.2.isStrictSegal⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X C rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros
  change ((1 + 1 : ℕ) : ℝ) = 2
  norm_num⟩

end GapUnblockJB102.Proofs
