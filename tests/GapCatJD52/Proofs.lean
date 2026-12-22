import GapCatJD52.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD52.Proofs
open GapCatJD52 Leanify.Types CategoryTheory

theorem arrEq {D : Type} [Leanify.Types.SmallCategory D] {X Y : D} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : ArrowsOf D) = ⟨X, Y, g⟩) : f = g := by
  cases h; rfl
section
variable {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F G H : UFunctorOf C D}
theorem joinedge (X : C) (Y : D) (f : (Join.left X : Join C D) ⟶ Join.right Y) : f = Join.edge X Y := Subsingleton.elim _ _
theorem joinnone (X : C) (Y : D) (f : (Join.right Y : Join C D) ⟶ Join.left X) : False := (Join.false_of_right_to_left f).elim
theorem joininit (h : Limits.HasInitial C) : Limits.HasInitial (Join C D) := by
  have i : ∀ Y : Join C D, Nonempty (Unique ((Join.left (⊥_ C) : Join C D) ⟶ Y)) := by
    rintro (Y | Y)
    · exact ⟨⟨⟨(Join.inclLeft C D).map (Limits.initial.to Y)⟩, fun f => by
        obtain ⟨g, rfl⟩ := (Join.inclLeft C D).map_surjective f
        exact congrArg _ (Subsingleton.elim _ _)⟩⟩
    · exact ⟨⟨⟨Join.edge _ _⟩, fun f => Subsingleton.elim _ _⟩⟩
  have := fun Y => (i Y).some
  exact Limits.hasInitial_of_unique (Join.left (⊥_ C) : Join C D)
theorem jointerm (h : Limits.HasTerminal D) : Limits.HasTerminal (Join C D) := by
  have i : ∀ X : Join C D, Nonempty (Unique (X ⟶ (Join.right (⊤_ D) : Join C D))) := by
    rintro (Y | Y)
    · exact ⟨⟨⟨Join.edge _ _⟩, fun f => Subsingleton.elim _ _⟩⟩
    · exact ⟨⟨⟨(Join.inclRight C D).map (Limits.terminal.from Y)⟩, fun f => by
        obtain ⟨g, rfl⟩ := (Join.inclRight C D).map_surjective f
        exact congrArg _ (Subsingleton.elim _ _)⟩⟩
  have := fun Y => (i Y).some
  exact Limits.hasTerminal_of_unique (Join.right (⊤_ D) : Join C D)
end
/- commaleft -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D _ C _ F G H h
  exact ⟨Comma.mapLeftIso G h.some⟩⟩
/- commaex -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D _ C _ F G Z W X Y f h
  obtain ⟨h, h'⟩ := h
  subst h h'
  exact ⟨⟨Z, W, f⟩, rfl, rfl, rfl⟩⟩
/- commacons -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D _ C _ F G P Q h S T hS hT hh
  subst hS hT
  obtain ⟨h1, h2⟩ := hh
  have h1 : IsIso h.left := h1
  have h2 : IsIso h.right := h2
  exact (Comma.isoMk (asIso h.left) (asIso h.right) h.w).isIso_hom⟩
/- joinedge -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D _ C _ X Y S T P Q f hS hT h
  subst hS hT
  obtain ⟨h, h'⟩ := h
  subst h h'
  exact congrArg (fun k => (⟨_, _, k⟩ : ArrowsOf (Join C D))) (joinedge X Y f)⟩
/- joinnone -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro D _ C _ X Y S T P Q f hS hT
  subst hS hT
  by_contra h
  push Not at h
  obtain ⟨h, h'⟩ := h
  subst h h'
  exact joinnone X Y f⟩
/- joininit -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro D _ C _ h
  obtain ⟨s, ⟨h⟩⟩ := h
  have := joininit (C := C) (D := D) h.hasInitial
  exact ⟨_, ⟨Limits.initialIsInitial⟩⟩⟩
/- jointerm -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro D _ C _ h
  obtain ⟨s, ⟨h⟩⟩ := h
  have := jointerm (C := C) (D := D) h.hasTerminal
  exact ⟨_, ⟨Limits.terminalIsTerminal⟩⟩⟩

end GapCatJD52.Proofs
