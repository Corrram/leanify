import GapCuratedQT3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT3.Proofs
open GapCuratedQT3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.contMDiff⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h.continuous⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact h.continuous⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact h.isMIntegralCurveOn _⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact h.isMIntegralCurveAt _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; rw [show _ = fun x => x⁻¹ from funext h]; exact contMDiff_inv _ _⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ _ _ _ _ f h; rw [show f = fun x : G => -x from funext h]; exact contMDiff_neg _ _⟩

end GapCuratedQT3.Proofs
