import GapSortJF7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF7.Proofs
open GapSortJF7 Leanify.Types CategoryTheory

/- regenerate -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; refine le_antisymm (fun X S hS => ?_) (CategoryTheory.Precoverage.toGrothendieck_le_iff_le_toPrecoverage.2 le_rfl)
  rw [← CategoryTheory.Sieve.generate_sieve S]; exact CategoryTheory.Precoverage.generate_mem_toGrothendieck ((CategoryTheory.GrothendieckTopology.arrows_mem_toPrecoverage_iff _ S).2 hS)⟩
/- topcomposition -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact inferInstanceAs (CategoryTheory.Precoverage.IsStableUnderComposition _)⟩
/- topisos -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact inferInstanceAs (CategoryTheory.Precoverage.HasIsos _)⟩
/- topbasechange -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; exact inferInstanceAs (CategoryTheory.Precoverage.IsStableUnderBaseChange _)⟩
/- pretopologypullbacks -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact inferInstanceAs (CategoryTheory.Precoverage.HasPullbacks _)⟩
/- pretopologyisos -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨L, rfl⟩ := h; exact ⟨fun f _ => L.has_isos f⟩⟩
/- coveragegenerates -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h _ _; obtain ⟨L, rfl⟩ := h; subst_vars; rw [CategoryTheory.Coverage.toGrothendieck_toPrecoverage]; exact L.generates_toGrothendieck⟩
/- morclass -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; unfold JFSetOfMorOf; rw [CategoryTheory.MorphismProperty.morphismProperty_precoverage]; rfl⟩
/- morunion -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; exact ⟨fun h₁ h₂ _ _ h => h.elim (fun h => h₁ h) (fun h => h₂ h)⟩⟩
/- morcomposition -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ W K hK h; subst hK; have : (JFMorPropertyOf W).IsStableUnderComposition := h
  exact inferInstanceAs (CategoryTheory.Precoverage.IsStableUnderComposition (JFMorPropertyOf W).precoverage)⟩

end GapSortJF7.Proofs
