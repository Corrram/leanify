import GapCatJD32.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD32.Proofs
open GapCatJD32 Leanify.Types CategoryTheory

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
theorem mon_equiv {C D : Type} [Category.{0} C] [Category.{0} D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] : F.mapMon.IsEquivalence := by
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := (inferInstance : F.Monoidal)
  let _ : e.inverse.Monoidal := .ofChosenFiniteProducts _
  have _ : e.IsMonoidal := adj_mon e.toAdjunction
  exact (inferInstanceAs e.mapMon.functor.IsEquivalence)
theorem grp_equiv {C D : Type} [Category.{0} C] [Category.{0} D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] : F.mapGrp.IsEquivalence := by
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := (inferInstance : F.Monoidal)
  let _ : e.inverse.Monoidal := .ofChosenFiniteProducts _
  have _ : e.IsMonoidal := adj_mon e.toAdjunction
  exact (inferInstanceAs e.mapGrp.functor.IsEquivalence)
/- mapequivmon -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h; exact h.1, by
  unfold claim0
  intro C _ _ D _ _ F _ ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.IsEquivalence F := hf
  exact mon_equiv F⟩
/- mapadjmon -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i h; exact h.1, by
  unfold claim1
  intro C _ _ D _ _ F G ⟨h, ⟨h2⟩, ⟨a⟩⟩
  rw [dite_eq_left h]
  let _ := h.some
  let _ := h2
  have _ := adj_mon a
  exact ⟨_, ⟨a.mapMon⟩⟩⟩
/- mapequivgrp -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; rename_i h; exact h.1, by
  unfold claim2
  intro C _ _ D _ _ F _ ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.IsEquivalence F := hf
  exact grp_equiv F⟩
/- mapadjgrp -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact h.1, by
  unfold claim3
  intro C _ _ D _ _ F G ⟨h, ⟨h2⟩, ⟨a⟩⟩
  rw [dite_eq_left h]
  let _ := h.some
  let _ := h2
  have _ := adj_mon a
  exact ⟨_, ⟨a.mapGrp⟩⟩⟩

end GapCatJD32.Proofs
