import GapDiagramPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramPresentations.Proofs
open GapDiagramPresentations Leanify.Types CategoryTheory

theorem limitJoint {C : Type} [Leanify.Types.SmallCategory C] (P : JFPrLimitOf C) :
    JFPrLimitJointOf P := by
  intro Z f g h
  exact P.2.2.isLimit.hom_ext h

theorem colimitJoint {C : Type} [Leanify.Types.SmallCategory C] (P : JFPrColimitOf C) :
    JFPrColimitJointOf P := by
  intro Z f g h
  exact P.2.2.isColimit.hom_ext h

theorem sinkJoint {C : Type} [Leanify.Types.SmallCategory C] {E : JFMorFamilyOf C}
    (P : JFPrEffectiveOf C) (h : JFPrEffectiveForOf E P) : JFPrSinkJointOf E := by
  change P.1 = E at h
  subst E
  let _ : EffectiveEpiFamily P.1.2.X P.1.2.f := ⟨⟨P.2⟩⟩
  intro Z f g e
  exact EffectiveEpiFamily.hom_ext P.1.2.X P.1.2.f f g e

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i Z f g h
  exact limitJoint _ Z f g h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i Z f g h
  exact colimitJoint _ Z f g h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i e Z f g h
  exact sinkJoint _ e Z f g h⟩

end GapDiagramPresentations.Proofs
