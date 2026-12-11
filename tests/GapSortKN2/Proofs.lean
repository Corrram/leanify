import GapSortKN2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKN2.Proofs
open GapSortKN2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros V G x y h; exact G.ne_of_adj h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros V G A e h; exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le A) h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros V G v e h; exact h.1⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros V A e h; rw [SimpleGraph.edgeSet_fromEdgeSet] at h; exact h.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros V G e h hd; induction e using Sym2.ind with | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp hd; exact (SimpleGraph.isBridge_iff.mp h) (SimpleGraph.Reachable.refl _)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros X _ x y h; exact WithTop.coe_le_coe.mpr h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact WithTop.coe_lt_top _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros X _ x y h; exact WithBot.coe_lt_coe.mpr h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact bot_le⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; rfl⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; subst_vars; rfl⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro X _ A h x _; exact h, by
  unfold claim13; intro X _ A h x hx; split; exact Finset.le_max (h.mem_toFinset.mpr hx); contradiction⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; intro X _ A h x _; exact h, by
  unfold claim14; intro X _ A h x hx; split; exact Finset.min_le (h.mem_toFinset.mpr hx); contradiction⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros X _ l x h; exact List.le_maximum_of_mem' h⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros X _ l x h; exact List.minimum_le_of_mem' h⟩
end GapSortKN2.Proofs
