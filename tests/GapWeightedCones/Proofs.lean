import GapWeightedCones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWeightedCones.Proofs
open GapWeightedCones Leanify.Types CategoryTheory

theorem wedgeDinatural {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCWedgeOf C) :
    JFSCWedgeDinaturalOf T := fun _ _ f => T.2.2.condition f
theorem cowedgeDinatural {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCCowedgeOf C) :
    JFSCCowedgeDinaturalOf T := fun _ _ f => T.2.2.condition f
theorem weightedJoint {C : Type} [Leanify.Types.SmallCategory C] {T : JFSCWeightOf C}
    (H : JFSCWitnessOf C) (h : JFSCWitnessForOf T H) : JFSCJointOf T := by
  rw [← show H.1 = T from h]
  exact fun _ _ _ e => CategoryTheory.Limits.WeightedCone.IsLimit.hom_ext H.2 (fun x => e _ x)
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply wedgeDinatural⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply cowedgeDinatural⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i H e Z f g h
  exact weightedJoint H e Z f g h⟩

end GapWeightedCones.Proofs
