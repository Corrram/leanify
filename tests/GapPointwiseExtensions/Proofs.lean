import GapPointwiseExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPointwiseExtensions.Proofs
open GapPointwiseExtensions Leanify.Types CategoryTheory

theorem universalLeft {C D H : Type} [Leanify.Types.SmallCategory C]
    [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] {E : JFLeftExtOf C D H}
    (h : JFLeftPointwiseOf E) : JFLeftExtUniversalOf E :=
  ⟨CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtension.isUniversal h.some⟩

theorem atLeft {C D H : Type} [Leanify.Types.SmallCategory C]
    [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] {E : JFLeftExtOf C D H}
    (X : D) (h : JFLeftPointwiseOf E) : JFLeftPointwiseAtOf X E :=
  ⟨h.some X⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact universalLeft h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i X h
  exact atLeft X h⟩

theorem universalRight {C D H : Type} [Leanify.Types.SmallCategory C]
    [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] {E : JFRightExtOf C D H}
    (h : JFRightPointwiseOf E) : JFRightExtUniversalOf E :=
  ⟨CategoryTheory.Functor.RightExtension.IsPointwiseRightKanExtension.isUniversal h.some⟩

theorem atRight {C D H : Type} [Leanify.Types.SmallCategory C]
    [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] {E : JFRightExtOf C D H}
    (X : D) (h : JFRightPointwiseOf E) : JFRightPointwiseAtOf X E :=
  ⟨h.some X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  exact universalRight h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i X h
  exact atRight X h⟩

end GapPointwiseExtensions.Proofs
