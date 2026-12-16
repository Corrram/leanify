import GapSortJF35.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF35.Proofs
open GapSortJF35 Leanify.Types CategoryTheory

/- restrictiso -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim0; intro S _ R _ f hf X Y g Z T; obtain ⟨φ, rfl⟩ := hf; have hd : JFRestrictFunctor (⇑φ) = ModuleCat.restrictScalars.{0} (Exists.choose (⟨φ, rfl⟩ : ∃ ψ : R →+* S, ⇑ψ = ⇑φ)) := dite_eq_left _; have : (JFRestrictFunctor (⇑φ)).ReflectsIsomorphisms := hd ▸ inferInstance; exact ⟨fun h => CategoryTheory.isIso_of_reflects_iso g (JFRestrictFunctor (⇑φ)), fun h => inferInstance⟩⟩
/- restrictobject -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; constructor; (show Leanify.Types.IsRingHom _; assumption); intro; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim1; intros; rename_i h; obtain ⟨⟨i⟩, rfl, rfl⟩ := h; exact ⟨(JFRestrictFunctor _).mapIso i⟩⟩
/- restrictidentity -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim2; intro R _ f hf X Y hid h; obtain ⟨φ, rfl⟩ := hf; have e : φ = RingHom.id R := RingHom.ext hid; subst e; subst h; have hx : ∃ ψ : R →+* R, ⇑ψ = ⇑(RingHom.id R) := ⟨RingHom.id R, rfl⟩; have hc : hx.choose = RingHom.id R := DFunLike.coe_injective hx.choose_spec; have hd : JFRestrictFunctor (⇑(RingHom.id R)) = ModuleCat.restrictScalars.{0} hx.choose := dite_eq_left hx; rw [hd, hc]; exact ⟨(ModuleCat.restrictScalarsId R).app X⟩⟩
/- extendidentity -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim3; intro R _ f hf X Y hid h; obtain ⟨φ, rfl⟩ := hf; have e : φ = RingHom.id R := RingHom.ext hid; subst e; subst h; have hx : ∃ ψ : R →+* R, ⇑ψ = ⇑(RingHom.id R) := ⟨RingHom.id R, rfl⟩; have hc : hx.choose = RingHom.id R := DFunLike.coe_injective hx.choose_spec; have hd : JFExtendFunctor (⇑(RingHom.id R)) = ModuleCat.extendScalars.{0} hx.choose := dite_eq_left hx; rw [hd, hc]; exact ⟨(ModuleCat.extendScalarsId R).app X⟩⟩

end GapSortJF35.Proofs
