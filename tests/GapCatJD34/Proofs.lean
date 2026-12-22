import GapCatJD34.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD34.Proofs
open GapCatJD34 Leanify.Types CategoryTheory

theorem adj_mon {C D : Type} [Category.{0} C] [Category.{0} D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) [F.Monoidal] [G.Monoidal] : a.IsMonoidal where
  leftAdjoint_ε := by
    rw [← cancel_mono (Functor.OplaxMonoidal.η G)]
    exact CartesianMonoidalCategory.toUnit_unique _ _
  leftAdjoint_μ X Y := by
    rw [← cancel_mono (Functor.OplaxMonoidal.δ G X Y)]
    apply CartesianMonoidalCategory.hom_ext
    · simp [← Functor.map_comp]
      simp
    · simp [← Functor.map_comp]
      simp
theorem commmon_equiv {C D : Type} [Category.{0} C] [Category.{0} D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.IsEquivalence] : F.mapCommMon.IsEquivalence := by
  let e := F.asEquivalence
  let _ : e.functor.Braided := (inferInstance : F.Braided)
  let _ : e.inverse.Braided := .ofChosenFiniteProducts _
  have _ : e.IsMonoidal := adj_mon e.toAdjunction
  exact (inferInstanceAs e.mapCommMon.functor.IsEquivalence)
theorem commgrp_equiv {C D : Type} [Category.{0} C] [Category.{0} D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.IsEquivalence] : F.mapCommGrp.IsEquivalence := by
  let e := F.asEquivalence
  let _ : e.functor.Braided := (inferInstance : F.Braided)
  let _ : e.inverse.Braided := .ofChosenFiniteProducts _
  have _ : e.IsMonoidal := adj_mon e.toAdjunction
  exact (inferInstanceAs e.mapCommGrp.functor.IsEquivalence)
/- mapequivcommmon -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h; exact h.1, by
  unfold claim0
  intro C _ _ _ D _ _ _ F _ ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.IsEquivalence F := hf
  exact commmon_equiv F⟩
/- mapadjcommmon -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i h; exact h.1, by
  unfold claim1
  intro C _ _ _ D _ _ _ F G ⟨h, ⟨h2⟩, ⟨a⟩⟩
  rw [dite_eq_left h]
  let _ := h.some
  let _ := h2
  have _ := adj_mon a
  exact ⟨_, ⟨a.mapCommMon⟩⟩⟩
/- mapequivcommgrp -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; rename_i h; exact h.1, by
  unfold claim2
  intro C _ _ _ D _ _ _ F _ ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.IsEquivalence F := hf
  exact commgrp_equiv F⟩
/- mapadjcommgrp -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact h.1, by
  unfold claim3
  intro C _ _ _ D _ _ _ F G ⟨h, ⟨h2⟩, ⟨a⟩⟩
  rw [dite_eq_left h]
  let _ := h.some
  let _ := h2
  have _ := adj_mon a
  exact ⟨_, ⟨a.mapCommGrp⟩⟩⟩

end GapCatJD34.Proofs
