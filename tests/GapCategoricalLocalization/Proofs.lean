import GapCategoricalLocalization.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoricalLocalization.Proofs
open GapCategoricalLocalization Leanify.Types CategoryTheory

theorem imageObj {C : Type} [Leanify.Types.SmallCategory C] (A : JFLocObjectOf C) :
    JFLocImageOf A := (Localization.Construction.objEquiv (UMorphismPropertyOf A.1)).surjective A.2

theorem inverted {C : Type} [Leanify.Types.SmallCategory C] (P : JFLocHomOf C)
    (h : JFLocHomDenOf P) : JFLocHomIsoOf P := by
  obtain ⟨f,hf,e⟩ := h
  unfold JFLocHomIsoOf
  rw [e, Localization.SmallHom.equiv_mk]
  exact (UMorphismPropertyOf P.1).Q_inverts _ hf

theorem represented {C : Type} [Leanify.Types.SmallCategory C] (P : JFLocLCHomOf C) :
    JFLocLCRepresentedOf P :=
  MorphismProperty.LeftFraction.Localization.Hom.mk_surjective P.2.2.2.2

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply imageObj⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply imageObj⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  exact inverted _ h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  apply represented⟩

end GapCategoricalLocalization.Proofs
