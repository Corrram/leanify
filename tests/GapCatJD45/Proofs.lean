import GapCatJD45.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD45.Proofs
open GapCatJD45 Leanify.Types CategoryTheory


theorem iso_of_eq {C : Type*} [Category* C] {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : (⟨X, ⟨Y, f⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨Z, ⟨W, g⟩⟩) (hg : IsIso g) : IsIso f := by
  cases h
  exact hg

section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F H : C ⥤ D} {G : D ⥤ C} (t : Adjunction.Triple F G H)
theorem lr_iso [F.Full] [F.Faithful] [H.Full] [H.Faithful] (hG : G.IsEquivalence) : IsIso t.leftToRight := by
  have : ∀ X, IsIso (t.leftToRight.app X) := fun X => by
    rw [Adjunction.Triple.leftToRight_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _
theorem rl_iso [G.Full] [G.Faithful] (hG : G.IsEquivalence) : IsIso t.rightToLeft := by
  have : F.IsEquivalence := t.adj₁.isEquivalence_left_of_isEquivalence_right
  have : H.IsEquivalence := t.adj₂.isEquivalence_right_of_isEquivalence_left
  have : ∀ X, IsIso (t.rightToLeft.app X) := fun X => by
    have e := t.map_rightToLeft_app X
    have : IsIso (G.map (t.rightToLeft.app X)) := by rw [e]; infer_instance
    exact isIso_of_reflects_iso _ G
  exact NatIso.isIso_of_isIso_app _
end
/- tripleff -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C _ D _ F H G _ _ ⟨⟨h⟩, ⟨k⟩, ⟨l⟩⟩
  have e := (Adjunction.Triple.mk h k).fullyFaithfulEquiv l
  exact ⟨e⟩⟩
/- tripleffr -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C _ D _ F H G _ _ ⟨⟨h⟩, ⟨k⟩, ⟨l⟩⟩
  have e := (Adjunction.Triple.mk h k).fullyFaithfulEquiv.symm l
  exact ⟨e⟩⟩
/- triplelr -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro C _ D _ F H G α _ ⟨⟨t, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩, hG⟩
  · exact iso_of_eq h (lr_iso t hG)
  · exact iso_of_eq h (rl_iso t hG)⟩
/- triplerl -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro C _ D _ F H G _ β ⟨⟨t, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩, hG⟩
  · exact iso_of_eq h (lr_iso t hG)
  · exact iso_of_eq h (rl_iso t hG)⟩
/- filtcomp -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro I _ C _ F S α X i j ⟨β, hα, h⟩
  cases hα
  exact h i⟩
/- filtobj -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro I _ C _ F S α X i _ ⟨β, hα, h⟩
  cases hα
  rfl⟩
/- filtmono -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro I _ C _ F S α X i j u v ⟨β, hα, h⟩
  have e : F.map u ≫ β.app j = β.app i := by simp
  have := h i
  rw [← e] at this
  exact mono_of_mono (F.map u) (β.app j)⟩
/- filteq -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro I _ C _ F S α X i j u v ⟨β, hα, h⟩
  have := h j
  rw [← cancel_mono (β.app j)]
  exact (by simp : F.map u ≫ β.app j = β.app i).trans (by simp : F.map v ≫ β.app j = β.app i).symm⟩

end GapCatJD45.Proofs
