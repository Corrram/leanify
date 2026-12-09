import GapDeviceQN3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQN3.Proofs
open GapDeviceQN3 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; have := ‹Leanify.Types.YIsZeroOrProbabilityMeasureOf _›; simp, by
  unfold claim0; intros; rfl⟩
end GapDeviceQN3.Proofs
