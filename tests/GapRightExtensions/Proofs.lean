import GapRightExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightExtensions.Proofs
open GapRightExtensions Leanify.Types CategoryTheory

theorem uniqueRight {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    [Leanify.Types.SmallCategory H] {L : UFunctorOf C D} {F : UFunctorOf C H}
    {E V : JFRightExtOf C D H}
    (he : JFRightExtOfFunctorOf F E) (he' : JFRightExtAlongOf L E)
    (hv : JFRightExtOfFunctorOf F V) (hv' : JFRightExtAlongOf L V)
    (h : JFRightExtUniversalOf E ∧ JFRightExtUniversalOf V) :
    Nonempty (JFRightExtFunOf E ≅ JFRightExtFunOf V) := by
  obtain ⟨L₁, F₁, E⟩ := E
  obtain ⟨L₂, F₂, V⟩ := V
  change F₁ = F at he
  change F₂ = F at hv
  change L₁ = L at he'
  change L₂ = L at hv'
  subst L₁ L₂ F₁ F₂
  have i : E ≅ V := Limits.IsTerminal.uniqueUpToIso h.1.some h.2.some
  exact ⟨(CostructuredArrow.proj _ _).mapIso i⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D _ H _ F L E he V hv G K hg hk h
  subst G K
  exact uniqueRight he.1 he.2 hv.1 hv.2 h⟩

end GapRightExtensions.Proofs
