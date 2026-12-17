import GapUnblockJB18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB18.Proofs
open GapUnblockJB18 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact le_rfl, by
  unfold claim0; intro X _ μ f ν _ A hA h0 h
  rw [h.2.2 A hA, MeasureTheory.withDensityᵥ_apply h.1 hA]
  exact MeasureTheory.setIntegral_measure_zero _ (by simpa using h0)⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro E _ _ _ X _ z s t _ a ha; exact ⟨le_rfl, fun _ _ => ha⟩, by
  unfold claim1; intro E _ _ _ X _ μ f ν _ A hA h0 h
  rw [h.2.2, MeasureTheory.withDensityᵥ_apply h.2.1 hA]
  exact MeasureTheory.setIntegral_measure_zero _ (by simpa using h0)⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact fun S T f => Profinite.epi_iff_surjective f⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; exact fun S T f => CompHaus.epi_iff_surjective f⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; exact fun S T f => LightProfinite.epi_iff_surjective f⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; exact fun S T f => Stonean.epi_iff_surjective f⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; exact fun S T f h => CategoryTheory.ConcreteCategory.mono_of_injective f h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; exact fun S T f h => CompHausLike.isIso_of_bijective f h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; exact fun S T f h => LightProfinite.isIso_of_bijective f h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro S T f h; have := h; exact CategoryTheory.isIso_of_reflects_iso f Profinite.toTopCat⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro S T f h; have := h; exact CategoryTheory.isIso_of_reflects_iso f compHausToTop⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso LightProfinite.toTopCat f⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso (Stonean.toCompHaus.comp compHausToTop) f⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; exact fun S T f h => CompHausLike.isIso_of_bijective f h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; exact fun S T f h => h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; exact fun S T f h => h⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro S T f h; have := h; exact CategoryTheory.isIso_of_reflects_iso f lightToProfinite⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; exact fun S h => h⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro S h; have : Finite S.toTop := h; exact (Quotient.finite _ : Finite (ConnectedComponents S.toTop))⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro S T f h y
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨(x : ConnectedComponents S.toTop), rfl⟩⟩

end GapUnblockJB18.Proofs
