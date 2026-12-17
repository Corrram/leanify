import GapFreeBicategories.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreeBicategories.Proofs
open GapFreeBicategories Leanify.Types CategoryTheory

theorem pathLength {C : Type} [Leanify.Types.SmallQuiver C] {X Y : CategoryTheory.FreeBicategory C}
    {f g : X ⟶ Y} (H : CategoryTheory.FreeBicategory.Hom₂ f g) : JFHDLength f = JFHDLength g := by
  induction H with
  | id => rfl
  | vcomp _ _ i j => exact i.trans j
  | whisker_left _ _ i => exact congrArg (fun x => _ + x) i
  | whisker_right _ _ i => exact congrArg (fun x => x + _) i
  | associator => exact Nat.add_assoc _ _ _
  | associator_inv => exact (Nat.add_assoc _ _ _).symm
  | left_unitor => exact Nat.zero_add _
  | left_unitor_inv => exact (Nat.zero_add _).symm
  | right_unitor => rfl
  | right_unitor_inv => rfl
theorem coherenceLength {C : Type} [Leanify.Types.SmallQuiver C] (H : JFHDCoherenceOf C) :
    JFHDCountOf (JFHDCoherenceToOf H) (JFHDCoherenceFromOf H) :=
  pathLength H.2.2.2.2
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  rw [h.1,h.2]
  apply coherenceLength⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  rcases h with ⟨rfl,rfl,h⟩
  exact h⟩

end GapFreeBicategories.Proofs
