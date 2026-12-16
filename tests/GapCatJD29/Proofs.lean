import GapCatJD29.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD29.Proofs
open GapCatJD29 Leanify.Types CategoryTheory

theorem class_iso {C : Type} [Category.{0} C] (K : Subobject.Classifier C) {Y : C} (e : K.Ω ⟶ Y) (h : IsIso e) :
    ∃ L : Subobject.Classifier C, (⟨L.Ω₀, L.Ω, L.truth⟩ : Σ X Y : C, X ⟶ Y) = ⟨K.Ω₀, Y, K.truth ≫ e⟩ :=
  ⟨K.ofIso (asIso e) (Iso.refl _) K.χ₀ (K.truth ≫ e) (by simp), rfl⟩
theorem class_equiv {C D : Type} [Category.{0} C] [Category.{0} D] (K : Subobject.Classifier C) (F : C ⥤ D) [F.IsEquivalence] :
    ∃ L : Subobject.Classifier D, (⟨L.Ω₀, L.Ω, L.truth⟩ : Σ X Y : D, X ⟶ Y) = ⟨F.obj K.Ω₀, F.obj K.Ω, F.map K.truth⟩ :=
  ⟨K.ofEquivalence F.asEquivalence, rfl⟩
/- classmono -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ A B X Y t s e ⟨K, h⟩
  cases h
  exact K.mono_truth⟩
/- classterminal -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ A B X Y t s e ⟨K, h⟩
  cases h
  exact ⟨K.isTerminalΩ₀⟩⟩
/- classunique -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ A B X Y t s e ⟨⟨K, h⟩, ⟨L, k⟩⟩
  cases h
  cases k
  exact ⟨Subobject.Classifier.uniqueUpToIso K L⟩⟩
/- classiso -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ A B X Y t s e ⟨⟨K, h⟩, he⟩
  cases h
  exact class_iso K e he⟩
/- classequiv -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ D _ F A B t ⟨hF, ⟨K, h⟩⟩
  cases h
  have hF : Functor.IsEquivalence F := hF
  exact class_equiv K F⟩

end GapCatJD29.Proofs
