import GapSortJF21.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF21.Proofs
open GapSortJF21 Leanify.Types CategoryTheory

/- zariskigen -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K J h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
/- etalegen -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K J h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
/- fppfgen -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K J h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
/- proetalegen -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K J h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
/- fpqcgen -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K J h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
/- surjectivegen -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K J h; obtain ⟨rfl, rfl⟩ := h
  refine AlgebraicGeometry.Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology.trans ?_
  exact CategoryTheory.Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck⟩
/- zariskipre -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro K h; subst h; exact (inferInstance : (AlgebraicGeometry.Scheme.zariskiPrecoverage.{0}).IsStableUnderComposition)⟩
/- etalepre -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K h; subst h
  have key : ∀ (P : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{0}) [P.IsStableUnderBaseChange], (AlgebraicGeometry.Scheme.precoverage P).IsStableUnderBaseChange := fun _ => inferInstance
  exact key @AlgebraicGeometry.Etale⟩
/- compactpre -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K h; subst h; exact (inferInstance : (AlgebraicGeometry.Scheme.qcPrecoverage.{0}).IsStableUnderSup)⟩
/- fppfpre -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K h; subst h; exact ⟨fun f _ => AlgebraicGeometry.Scheme.zariskiPrecoverage_le_fppfPrecoverage _ (CategoryTheory.Precoverage.mem_coverings_of_isIso f)⟩⟩
/- fpqcpre -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro K h; subst h
  have key : ∀ (P : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{0}), AlgebraicGeometry.Scheme.JointlySurjective (AlgebraicGeometry.Scheme.precoverage P) := fun _ => inferInstance
  have := key @AlgebraicGeometry.Flat
  exact ⟨fun R h x => AlgebraicGeometry.Scheme.JointlySurjective.exists_eq (K := AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Flat) R h.2 x⟩⟩
/- classgen -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; rename_i h; exact CategoryTheory.Precoverage.toGrothendieck_mono (AlgebraicGeometry.Scheme.precoverage_mono fun _ _ f hf => h _ hf)⟩
/- classcompact -/
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; subst_vars; exact CategoryTheory.Precoverage.toGrothendieck_mono inf_le_right⟩

end GapSortJF21.Proofs
