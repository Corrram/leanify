import GapCatJD57.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD57.Proofs
open GapCatJD57 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C JFSetCatOf)
theorem ellift (P : (JDSetFun F).Elements) (X Y : C) (f : X ⟶ Y) (h : X = (Functor.Elements.π (JDSetFun F)).obj P) :
   ∃ Q : (JDSetFun F).Elements, ∃ h : P ⟶ Q, (⟨_, _, (Functor.Elements.π (JDSetFun F)).map h⟩ : ArrowsOf C) = ⟨_, _, f⟩ := by
  subst h; exact ⟨(JDSetFun F).elementsMk Y ((JDSetFun F).map f P.val), Functor.Elements.homMk f rfl, rfl⟩
unseal JFSetCatOf in
theorem elcofil [Limits.HasFiniteLimits C] (h : Limits.PreservesFiniteLimits F) : IsCofiltered (JDSetFun F).Elements := by
  have : Limits.PreservesFiniteLimits (JDSetFun F) := h
  exact Functor.isCofiltered_elements (JDSetFun F)
end
/- eliso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ F P Q h S hS hh
  subst hS
  exact @isIso_of_reflects_iso _ _ _ _ _ _ h (Functor.Elements.π (JDSetFun F)) hh _⟩
/- elunder -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ F P Q h S hS
  subst hS
  rfl⟩
/- elfaithful -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ F P Q h S hS
  subst hS
  exact (inferInstance : (Functor.Elements.π (JDSetFun F)).Faithful)⟩
/- ellift -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ F P X Y f S hS h
  subst hS
  exact ellift F P X Y f h⟩
/- elcofiltered -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ F h
  exact elcofil F h⟩

end GapCatJD57.Proofs
