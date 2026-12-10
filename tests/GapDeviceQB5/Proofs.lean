import GapDeviceQB5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQB5.Proofs
open GapDeviceQB5 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; constructor <;> assumption, by
  unfold claim0; intros; split <;> first | exact Circle.angleDiff_nonneg _ _ | exact le_rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

end GapDeviceQB5.Proofs
