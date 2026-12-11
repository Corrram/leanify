import GapSortKT4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKT4.Proofs
open GapSortKT4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x y ⟨h1, h2⟩; exact le_antisymm h1 h2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; simp_all, by
  unfold claim2; intros; exact add_comm _ _⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp_all, by
  unfold claim3; intros; simp_all⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp_all⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp_all⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro x y h; exact EReal.exp_monotone h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; simp⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro a; exact EReal.coe_ennreal_nonneg a⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intros; simp_all, by
  unfold claim10; intros; simp_all⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; simp⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; exact ExpGrowth.expGrowthInf_le_expGrowthSup⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact LinearGrowth.linearGrowthInf_le_linearGrowthSup⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact Dynamics.coverEntropyInf_le_coverEntropy _ _⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; simp_all, by
  unfold claim15; intro u h1 h2
  have e : u = fun _ => 0 := funext fun s => by
    by_cases hs : Leanify.Prelude.isNat s
    · exact h2 s hs
    · exact h1 s hs
  subst e; simpa using LinearGrowth.linearGrowthSup_const (b := (0 : EReal)) (by simp) (by simp)⟩

end GapSortKT4.Proofs
