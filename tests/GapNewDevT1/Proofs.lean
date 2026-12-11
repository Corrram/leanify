import GapNewDevT1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNewDevT1.Proofs
open GapNewDevT1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i H x y h; exact ⟨H, rfl, Eq.symm (QuotientGroup.eq.mpr h)⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i I x y h; exact ⟨I.toAddSubgroup, rfl, Eq.symm (QuotientAddGroup.eq.mpr h)⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i I x y h; exact ⟨I, rfl, Eq.symm (Ideal.Quotient.eq.mpr h)⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i hN x y h; obtain ⟨p, rfl⟩ := hN; exact ⟨p, rfl, Eq.symm ((Submodule.Quotient.eq p).mpr h)⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i s x y h; exact (TQuotientMkOf_setoid s x y).mpr (s.iseqv.symm h)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i s x y h; subst h; split; exact Quotient.mk_out (s := ⟨⇑s, ‹_›⟩) x; exact absurd s.iseqv ‹_›⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; simp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; simp⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; simp⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; simp⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨hf, hg, e⟩ := h; exact ⟨hg, hf, e.symm⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨hf, hg, e⟩ := h; rw [TDite_pos hf, TDite_pos hg, e]⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i c f hf; obtain rfl : f = fun _ => c := funext hf; exact ⟨MeasureTheory.aestronglyMeasurable_const, rfl⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; obtain ⟨⟨hf, hg, e⟩, hf', hi⟩ := h; exact ⟨hg, by rw [← e]; exact hi⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i I J x h; exact ⟨I, J, h, rfl, rfl, Eq.symm (Ideal.Quotient.factor_mk h x)⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i N hN L hL x h; obtain ⟨p, rfl⟩ := hN; obtain ⟨q, rfl⟩ := hL; exact ⟨p, q, fun t ht => h t ht, rfl, rfl, Eq.symm (Submodule.factor_mk (fun t ht => h t ht) x)⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i f hf I J x h; obtain ⟨φ, rfl⟩ := hf; refine ⟨I, J, φ, fun t ht => h _ ⟨t, ht, rfl⟩, rfl, rfl, rfl, ?_⟩; rfl⟩

end GapNewDevT1.Proofs
