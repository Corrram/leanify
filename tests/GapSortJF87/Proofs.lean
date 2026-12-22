import GapSortJF87.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF87.Proofs
open GapSortJF87 Leanify.Types CategoryTheory AlgebraicGeometry

/- presentedfinite -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X M hM h; obtain ⟨X, M⟩ := M; have h : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M := h; obtain ⟨σ, h⟩ := h.exists_quasicoherentData; exact ⟨⟨σ.localGeneratorsData, ⟨fun i => (h.isFinite_presentation i).isFiniteType_generators⟩⟩, ⟨⟨σ⟩⟩⟩⟩
/- locallyqc -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X M hM h; obtain ⟨X, M⟩ := M; have h : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) M := h; obtain ⟨σ, h⟩ := h.exists_isLocallyFreeData; exact σ.quasiCoherentData.isQuasicoherent⟩
/- freeonset -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro I X; exact ⟨↥(Set.univ : Set I), ⟨CategoryTheory.Iso.refl _⟩⟩⟩
/- freesetlocally -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro I X; exact inferInstanceAs (SheafOfModules.IsLocallyFree (SheafOfModules.free (R := X.ringCatSheaf) (Set.univ : Set I)))⟩
/- sumfree -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro X M hM N hN; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨_, N⟩ := N; replace hN := hN.symm; subst hN; intros; exact rfl, by
  unfold claim4; intro X M hM N hN h; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨_, N⟩ := N; replace hN := hN.symm; subst hN; obtain ⟨⟨I, ⟨a⟩⟩, ⟨J, ⟨b⟩⟩⟩ := h; have e : JFModulesSumOf ⟨X, M⟩ ⟨X, N⟩ = _ := dite_eq_left rfl; delta JFModulesSumOf at e; rw [e]; exact ⟨I ⊕ J, ⟨CategoryTheory.Limits.coprod.mapIso a b ≪≫ SheafOfModules.freeSumIso I J⟩⟩⟩
/- sumsymmetric -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro X M hM N hN P hP; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨_, N⟩ := N; replace hN := hN.symm; subst hN; exact ⟨rfl, fun _ => rfl⟩, by
  unfold claim5; intro X M hM N hN P hP h; subst h; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨_, N⟩ := N; replace hN := hN.symm; subst hN; have e : JFModulesSumOf ⟨X, M⟩ ⟨X, N⟩ = _ := dite_eq_left rfl; delta JFModulesSumOf at e; have e2 : JFModulesSumOf ⟨X, N⟩ ⟨X, M⟩ = _ := dite_eq_left rfl; delta JFModulesSumOf at e2; rw [e, e2]; exact ⟨rfl, ⟨CategoryTheory.Limits.coprod.braiding M N⟩⟩⟩

end GapSortJF87.Proofs
