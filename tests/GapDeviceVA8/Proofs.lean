import GapDeviceVA8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA8.Proofs
open GapDeviceVA8 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro M _ N _ P _ S _ f ⟨F, hF⟩ g ⟨γ, hg⟩ x y hy z hz hloc
  have h : ∃ (T : Submonoid M) (k : T.LocalizationMap N), ((T : Set M) = S ∧ ⇑k = f) ∧ y ∈ T := by
    obtain ⟨K, hK, hL⟩ := hloc
    subst hF hK
    exact ⟨K, ⟨⟨F, map_mul F⟩, hL⟩, ⟨rfl, rfl⟩, hy⟩
  rw [dite_eq_left h] at hz
  have e := h.choose_spec.choose_spec.1.2
  rw [hz]
  exact (congrArg (_ * ·) (congrFun e y).symm).trans
    ((h.choose_spec.choose.mk'_spec x ⟨y, h.choose_spec.choose_spec.2⟩).trans (congrFun e x))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ N _ P _ S _ f ⟨F, hF⟩ g ⟨γ, hg⟩ x y hy z hz q hq hloc hu
  have h : ∃ (T : Submonoid M) (k : T.LocalizationMap N) (φ : M →* P), ((T : Set M) = S ∧ ⇑k = f ∧ ⇑φ = g) ∧ ∀ y : T, IsUnit (φ y) := by
    obtain ⟨K, hK, hL⟩ := hloc
    subst hF hK hg
    refine ⟨K, ⟨⟨F, map_mul F⟩, hL⟩, γ, ⟨rfl, rfl, rfl⟩, fun y => ?_⟩
    obtain ⟨_, w, _, h1, h2⟩ := hu y y.2
    exact ⟨⟨γ y, w, h1, h2⟩, rfl⟩
  rw [hq, dite_eq_left h]
  have e := h.choose_spec.choose_spec.choose_spec
  exact (congrArg _ (congrFun e.1.2.1 x).symm).trans ((h.choose_spec.choose.lift_eq e.2 x).trans (congrFun e.1.2.2 x))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ N _ P _ S _ f ⟨F, hF⟩ g ⟨γ, hg⟩ x y hy z hz hloc
  have h : ∃ (T : AddSubmonoid M) (k : T.LocalizationMap N), ((T : Set M) = S ∧ ⇑k = f) ∧ y ∈ T := by
    obtain ⟨K, hK, hL⟩ := hloc
    subst hF hK
    exact ⟨K, ⟨⟨F, map_add F⟩, hL⟩, ⟨rfl, rfl⟩, hy⟩
  rw [dite_eq_left h] at hz
  have e := h.choose_spec.choose_spec.1.2
  rw [hz]
  exact (congrArg (_ + ·) (congrFun e y).symm).trans
    ((h.choose_spec.choose.mk'_spec x ⟨y, h.choose_spec.choose_spec.2⟩).trans (congrFun e x))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ N _ P _ S _ f ⟨F, hF⟩ g ⟨γ, hg⟩ x y hy z hz q hq hloc hu
  have h : ∃ (T : AddSubmonoid M) (k : T.LocalizationMap N) (φ : M →+ P), ((T : Set M) = S ∧ ⇑k = f ∧ ⇑φ = g) ∧ ∀ y : T, IsAddUnit (φ y) := by
    obtain ⟨K, hK, hL⟩ := hloc
    subst hF hK hg
    refine ⟨K, ⟨⟨F, map_add F⟩, hL⟩, γ, ⟨rfl, rfl, rfl⟩, fun y => ?_⟩
    exact hu y y.2
  rw [hq, dite_eq_left h]
  have e := h.choose_spec.choose_spec.choose_spec
  exact (congrArg _ (congrFun e.1.2.1 x).symm).trans ((h.choose_spec.choose.lift_eq e.2 x).trans (congrFun e.1.2.2 x))⟩

end GapDeviceVA8.Proofs
