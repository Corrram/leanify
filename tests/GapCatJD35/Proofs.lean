import GapCatJD35.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD35.Proofs
open GapCatJD35 Leanify.Types CategoryTheory


theorem isIso_inr {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryCoproducts C] {X Y : C} (hX : Limits.IsInitial X) : IsIso (Limits.coprod.inr : Y ⟶ X ⨿ Y) :=
  ⟨Limits.coprod.desc (hX.to Y) (𝟙 Y), by simp, by
    apply Limits.coprod.hom_ext
    · exact hX.hom_ext _ _
    · simp⟩
/- monadadj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C _ D _ F G M X ⟨h, hM⟩
  exact congrArg Monad.toFunctor hM⟩
/- monadadjunit -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C _ D _ F G M X ⟨⟨k⟩, h, hM⟩
  have := k.full
  have := k.faithful
  change CategoryTheory.Monad C at M
  change M = h.toMonad at hM
  subst hM
  exact (inferInstanceAs (IsIso (h.unit.app X)))⟩
/- monadadjmult -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro C _ D _ F G M X ⟨⟨k⟩, h, hM⟩
  have := k.full
  have := k.faithful
  change CategoryTheory.Monad C at M
  change M = h.toMonad at hM
  subst hM
  exact (inferInstanceAs (IsIso (G.map (h.counit.app (F.obj X)))))⟩
/- monadid -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F G M _ h
  exact congrArg Monad.toFunctor h⟩
/- monadmultepi -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ D _ F G M X
  change CategoryTheory.Monad C at M
  have : IsSplitEpi (M.μ.app X) := ⟨⟨⟨M.η.app (M.obj X), M.left_unit X⟩⟩⟩
  exact (inferInstanceAs (Epi (M.μ.app X)))⟩
/- monadcoprod -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro C _ _ M X Y S ⟨hM, hS⟩
  change M = coprodMonad X at hM
  subst hM
  exact congrArg (fun T : C ⥤ C => T.obj Y) hS⟩
/- monadcoprodinit -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro C _ _ M X Y S ⟨hM, ⟨hX⟩⟩
  change M = coprodMonad X at hM
  subst hM
  exact isIso_inr hX⟩

end GapCatJD35.Proofs
