import GapUnblockJB34.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB34.Proofs
open GapUnblockJB34 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro G _ H _ _ ⟨ψ, rfl⟩ _ ⟨p, rfl⟩; exact ⟨p.comp ψ, rfl⟩⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro x ⟨i, rfl⟩ y ⟨⟨k, rfl⟩, _⟩ X _ _ _ s _ h; exact ⟨⟨⟨k, rfl⟩, h⟩, fun _ => ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩⟩, by
  unfold claim1; rintro _ ⟨i, rfl⟩ _ ⟨⟨k, rfl⟩, hik⟩ X _ _ _ b P H rfl
  rw [dite_eq_left H, Nat.floor_natCast]
  have e := H.choose_spec i
  rw [← e]
  refine (SchauderBasis.proj_apply_basis_mem H.choose k i).trans ?_
  rw [ite_eq_left (by exact_mod_cast hik)]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; intro X _ _ _ b H
  rw [dite_eq_left H]
  obtain ⟨C, hC⟩ := (jbschauder b H).exists_norm_proj_le
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC n)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ x y h
  have := congrArg (T2Quotient.lift (continuous_id : Continuous (id : X → X))) h
  simpa using this⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; assumption, by
  unfold claim4; intro I X _ _ _ b H
  rw [dite_eq_left H]
  obtain ⟨C, hC⟩ := H.choose.exists_norm_proj_le
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC n)⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro X _ C m _ _ A _ h1 h2 h3; exact ⟨h1, h3, h2⟩, by
  unfold claim5; rintro X _ C m _ _ A ⟨hA, hAC⟩ h1 h2 h3 rfl
  have H : JBAddContentMeasureDomOf m C := ⟨h1, h3, h2⟩
  rw [dite_eq_left H, ← H.2.2.choose_spec.1 A hAC]
  exact (MeasureTheory.trim_measurableSet_eq _ hA).trans (MeasureTheory.AddContent.measureCaratheodory_eq _ H.1 H.2.2.choose_spec.2 hAC)⟩

end GapUnblockJB34.Proofs
