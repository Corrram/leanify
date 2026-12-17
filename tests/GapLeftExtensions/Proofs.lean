import GapLeftExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeftExtensions.Proofs
open GapLeftExtensions Leanify.Types CategoryTheory

theorem uniqueLeft {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    [Leanify.Types.SmallCategory H] {L : UFunctorOf C D} {F : UFunctorOf C H}
    {E V : JFLeftExtOf C D H}
    (he : JFLeftExtOfFunctorOf F E) (he' : JFLeftExtAlongOf L E)
    (hv : JFLeftExtOfFunctorOf F V) (hv' : JFLeftExtAlongOf L V)
    (h : JFLeftExtUniversalOf E ∧ JFLeftExtUniversalOf V) :
    Nonempty (JFLeftExtFunOf E ≅ JFLeftExtFunOf V) := by
  obtain ⟨L₁, F₁, E⟩ := E
  obtain ⟨L₂, F₂, V⟩ := V
  change F₁ = F at he
  change F₂ = F at hv
  change L₁ = L at he'
  change L₂ = L at hv'
  subst L₁ L₂ F₁ F₂
  have i : E ≅ V := Limits.IsInitial.uniqueUpToIso h.1.some h.2.some
  exact ⟨(StructuredArrow.proj _ _).mapIso i⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D _ H _ F L E he V hv G K hg hk h
  subst G K
  exact uniqueLeft he.1 he.2 hv.1 hv.2 h⟩

end GapLeftExtensions.Proofs
