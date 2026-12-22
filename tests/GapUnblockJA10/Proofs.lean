import GapUnblockJA10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA10.Proofs
open GapUnblockJA10 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro x - y - R _ _ _ s t P _ ⟨q, hq, hq0⟩
  have h : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = ↑P :=
    ⟨⟨P, inferInstance, fun e => hq0 (by rw [e] at hq; simpa using hq)⟩, rfl⟩
  exact ⟨fun hs ht => ⟨⟨h, hs⟩, fun _ => ⟨h, ht⟩⟩, fun hh => ⟨h, mul_ne_zero hh.1 hh.2.1⟩⟩, by
  unfold claim0; rintro m - n - R _ _ _ x y P _ ⟨q, hq, hq0⟩ ⟨hx, hy, rfl, rfl⟩
  have h : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = ↑P :=
    ⟨⟨P, inferInstance, fun e => hq0 (by rw [e] at hq; simpa using hq)⟩, rfl⟩
  simp only [dite_eq_left h]
  rw [map_mul, WithZero.log_mul (h.choose.intValuation_ne_zero x hx) (h.choose.intValuation_ne_zero y hy)]; push_cast; ring⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro R _ _ _ P _ ⟨q, hq, hq0⟩ I s hs hI
  have h : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = ↑P :=
    ⟨⟨P, inferInstance, fun e => hq0 (by rw [e] at hq; simpa using hq)⟩, rfl⟩
  have hI' : Ideal.span (I : Set R) ≠ ⊥ := by
    rw [Ideal.span_eq]; rintro rfl; exact hI (by ext; exact Iff.rfl)
  exact ⟨h, hI'⟩, by
  unfold claim1; rintro R _ _ _ P _ ⟨q, hq, hq0⟩ I x hx hI
  have h : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = ↑P :=
    ⟨⟨P, inferInstance, fun e => hq0 (by rw [e] at hq; simpa using hq)⟩, rfl⟩
  have hI' : Ideal.span (I : Set R) ≠ ⊥ := by
    rw [Ideal.span_eq]; rintro rfl; exact hI (by ext; exact Iff.rfl)
  rw [dite_eq_left h]
  exact ((Ideal.iInf_maxPowDividing_eq hI').ge.trans (iInf_le _ h.choose)) (Ideal.subset_span hx)⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro R _ _ _ K _ _ _ P _ ⟨q, hq, hq0⟩ _ ⟨J, rfl⟩ hJ
  have h : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = ↑P :=
    ⟨⟨P, inferInstance, fun e => hq0 (by rw [e] at hq; simpa using hq)⟩, rfl⟩
  exact ⟨⟨J, (fun e => hJ (by rw [e]; ext; simp; exact Iff.rfl)), rfl⟩, h⟩, by
  unfold claim2; rintro R _ _ _ K _ _ _ P _ - I - -; split_ifs; exacts [⟨_, rfl⟩, ⟨0, Int.cast_zero⟩]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro x _ y _ R _ _ _ K _ _ _ t a; exact ⟨fun h1 h2 => ⟨h1, fun _ => h2⟩, fun h => mul_ne_zero h.1 h.2.1⟩, by
  unfold claim3; rintro m - n - R _ _ _ K _ _ _ f g ⟨hf, hg, rfl, rfl⟩
  classical
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hf) ((Valuation.ne_zero_iff _).2 hg)]; push_cast; ring⟩

end GapUnblockJA10.Proofs
