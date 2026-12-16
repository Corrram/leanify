import GapAntisymJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapAntisymJC1.Proofs
open GapAntisymJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ x y F h; exact h y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ F hF x hx q hq; exact (hF.toPFilter).mem_of_le hq hx⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X _ F ⟨G, rfl, hG⟩ x y h; by_contra hc; rw [not_or] at hc; exact hG.compl_ideal.toIdeal.sup_mem (x := x) (y := y) hc.1 hc.2 h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X _ a b rfl; exact Heyting.isRegular_compl _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X _ x y a b ⟨rfl, rfl⟩; constructor
  · intro h; exact ⟨toAntisymmetrization_le_toAntisymmetrization_iff.1 h.le, toAntisymmetrization_le_toAntisymmetrization_iff.1 h.ge⟩
  · rintro ⟨h, h2⟩; exact le_antisymm (toAntisymmetrization_le_toAntisymmetrization_iff.2 h) (toAntisymmetrization_le_toAntisymmetrization_iff.2 h2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ x y a b ⟨rfl, rfl, h⟩; exact toAntisymmetrization_le_toAntisymmetrization_iff.1 h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X _ x y a ⟨h, rfl⟩; have e := toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) x); rw [← h] at e; exact toAntisymmetrization_le_toAntisymmetrization_iff.1 e.ge⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ x; refine ⟨Interval.pure x, ?_⟩; rw [Interval.coe_pure]; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro X _ I ⟨J, rfl⟩ x hx y hy z ⟨h1, h2⟩; induction J using Interval.recBotCoe with
  | bot => exact absurd hx (by simp)
  | coe J => exact ⟨le_trans hx.1 h1, le_trans h2 hy.2⟩⟩

end GapAntisymJC1.Proofs
