import GapSortKT2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKT2.Proofs
open GapSortKT2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p; exact ENNReal.LpAddConst_lt_top p⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro K _; exact ⟨inferInstance, 0, by norm_num⟩, by
  unfold claim1; intro K _; simp [ringKrullDim_eq_zero_of_field]⟩
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X _ x _; exact ⟨⟨x⟩, 0, by norm_num⟩, by
  unfold claim2; intro X _ x h; let _ : Unique X := ⟨⟨x⟩, h⟩; rw [Order.krullDim_eq_zero_of_unique]; simp⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; exact ⟨0, by norm_num⟩, by
  unfold claim3; intro R _ M _ _ h; have : Subsingleton M := ⟨fun a b => (h a).trans (h b).symm⟩; simp [Module.length_eq_zero]⟩
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; norm_num, by
  unfold claim4; intro X _ A; exact Metric.coveringNumber_le_encard_self A⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; norm_num, by
  unfold claim5; intro X _ A; exact Metric.packingNumber_le_encard_self A⟩
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; exact ⟨0, by norm_num⟩, by
  unfold claim6; intro X r; simp; rfl⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; exact ⟨1, by norm_num⟩, by
  unfold claim7; intro G _; simp only [Nat.floor_one, Nat.cast_one]; rw [Monoid.le_minOrder]; intro x _ hx; exact_mod_cast hx.orderOf_pos⟩
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; exact ⟨1, by norm_num⟩, by
  unfold claim8; intro V G v; simp [SimpleGraph.ball]⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; exact ⟨1, by norm_num⟩, by
  unfold claim9; intro K _ E _ _ F _ _ n x f ⟨hn, h⟩; exact h.differentiableAt (by intro h0; have e : n = 0 := (by exact_mod_cast h0); subst e; simp at hn)⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro K _ E _ _ F _ _ n s x f h; exact h.contDiffWithinAt⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rfl⟩
theorem proof12 : obligation12 := ⟨by unfold meaningful12; intro R _ X w f h; exact ⟨⟨0, by norm_num⟩, h⟩, by
  unfold claim12; intros; simp⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro K _ E _ _ f z h; have e : f = fun _ => 0 := funext h; subst e; exact analyticAt_const, by
  unfold claim13; intro K _ E _ _ f z h; have e : f = fun _ => 0 := funext h; subst e; simp only [KSENatTopOf]; exact analyticOrderAt_eq_top.2 (Filter.Eventually.of_forall fun _ => rfl)⟩
theorem proof14 : obligation14 := ⟨by unfold meaningful14; intro R _ X a g f h; exact ⟨h, fun _ => h⟩, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intro R _ X f φ h; exact ⟨h, h⟩, by
  unfold claim15; intros; rfl⟩
theorem proof16 : obligation16 := ⟨by unfold meaningful16; intro X _ h; exact ⟨h, h⟩, by
  unfold claim16; intros; exact le_rfl⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intro R _ M _ _ h; exact ⟨h, h⟩, by
  unfold claim17; intros; exact le_rfl⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; exact le_rfl⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; rfl⟩

end GapSortKT2.Proofs
