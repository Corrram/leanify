import GapReaderRD1.Article

/-! # Proofs of the definitions and claims of `article.tex`

The claims test readings (several letters with one signature, an adjective with an object
after `with`, a list of hypotheses, and a notion with `modulo`); their
statements are Mathlib's, and each proof is short.

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReaderRD1.Proofs
open GapReaderRD1 Leanify.Types

theorem defined0 : wellDefined0 := True.intro
theorem defined1 : wellDefined1 := True.intro

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro x; simp [aligned]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro G _ g; simp [cancelling]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ x y z h; exact Commute.mul_right h.1 h.2.2⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ A B h; exact h.2.2⟩

theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; exact ⟨by simp_all, fun _ => by simp_all⟩, by
  unfold claim7; intros; assumption⟩
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; exact ⟨by simp_all, fun _ => by simp_all⟩, by
  unfold claim8; intros; assumption⟩

end GapReaderRD1.Proofs
