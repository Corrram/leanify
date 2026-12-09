import GapSortS3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortS3.Proofs
open GapSortS3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X; show ((Multiset.card (0 : Multiset X) : ℕ) : ℝ) = 0; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X s x n hn; subst hn; classical exact ⟨fun h => by exact_mod_cast Multiset.count_pos.mpr h, fun h => Multiset.count_pos.mp (by exact_mod_cast h)⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; simp⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X s x n hn h; subst hn; classical exact_mod_cast (Multiset.nodup_iff_count_le_one.mp h) x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; classical exact_mod_cast Multiset.card_erase_le⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; classical exact Multiset.nodup_dedup _⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X x n hn; simp; exact SFloorIntCast hn.1 hn.2⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; classical exact_mod_cast Multiset.countP_le_card _ _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; classical exact Multiset.mem_ndinsert_self _ _⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X s; exact_mod_cast (show 1 ≤ Multiset.card (Multiset.powerset s) by rw [Multiset.card_powerset]; exact Nat.one_le_two_pow)⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; simp⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; subst_vars; simp⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ s g hg x hx; subst hg; exact Multiset.gcd_dvd hx⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _ s m hm x hx; subst hm; exact Multiset.dvd_lcm hx⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ s m hm x hx; subst hm; exact Multiset.le_sup hx⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ s m hm x hx; subst hm; exact Multiset.inf_le hx⟩
end GapSortS3.Proofs
