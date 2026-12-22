import GapSortJF35B.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF35B.Proofs
open GapSortJF35B Leanify.Types CategoryTheory

/- extendepi -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim0; intro S _ R _ f hf X Y g Z T h; obtain ⟨φ, rfl⟩ := hf; have hd : JFExtendFunctor (⇑φ) = ModuleCat.extendScalars.{0} (Exists.choose (⟨φ, rfl⟩ : ∃ ψ : R →+* S, ⇑ψ = ⇑φ)) := dite_eq_left _; have := h; have : (JFExtendFunctor (⇑φ)).IsLeftAdjoint := hd ▸ inferInstance; exact CategoryTheory.Functor.map_epi (JFExtendFunctor (⇑φ)) g⟩
/- coextendmono -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim1; intro S _ R _ f hf X Y g Z T h; obtain ⟨φ, rfl⟩ := hf; have hd : JFCoextendFunctor (⇑φ) = ModuleCat.coextendScalars.{0} (Exists.choose (⟨φ, rfl⟩ : ∃ ψ : R →+* S, ⇑ψ = ⇑φ)) := dite_eq_left _; have := h; have : (JFCoextendFunctor (⇑φ)).IsRightAdjoint := hd ▸ (ModuleCat.restrictCoextendScalarsAdj _).isRightAdjoint; exact CategoryTheory.Functor.map_mono (JFCoextendFunctor (⇑φ)) g⟩
/- extendobject -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; constructor; (show Leanify.Types.IsRingHom _; assumption); intro; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim2; intros; rename_i h; obtain ⟨⟨i⟩, rfl, rfl⟩ := h; exact ⟨(JFExtendFunctor _).mapIso i⟩⟩
/- coextendobject -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; constructor; (show Leanify.Types.IsRingHom _; assumption); intro; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim3; intros; rename_i h; obtain ⟨⟨i⟩, rfl, rfl⟩ := h; exact ⟨(JFCoextendFunctor _).mapIso i⟩⟩

end GapSortJF35B.Proofs
