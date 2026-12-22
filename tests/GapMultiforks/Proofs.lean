import GapMultiforks.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMultiforks.Proofs
open GapMultiforks Leanify.Types CategoryTheory

theorem vertexMultifork {C : Type} [Leanify.Types.SmallCategory C]
    {D : JFMulticospanDiagramOf C} {K L : JFMultiforkOf C}
    (hk : JFMultiforkOverOf D K) (hl : JFMultiforkOverOf D L)
    (h : JFMultiforkUniversalOf K ∧ JFMultiforkUniversalOf L) :
    Nonempty (JFMultiforkPtOf K ≅ JFMultiforkPtOf L) := by
  obtain ⟨D₁,K⟩ := K
  obtain ⟨D₂,L⟩ := L
  change D₁ = D at hk
  change D₂ = D at hl
  subst D₁ D₂
  exact ⟨Limits.IsLimit.conePointUniqueUpToIso h.1.some h.2.some⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D K hk L hl X Y hx hy h
  subst X Y
  exact vertexMultifork hk hl h⟩

theorem vertexMulticofork {C : Type} [Leanify.Types.SmallCategory C]
    {D : JFMultispanDiagramOf C} {K L : JFMulticoforkOf C}
    (hk : JFMulticoforkOverOf D K) (hl : JFMulticoforkOverOf D L)
    (h : JFMulticoforkUniversalOf K ∧ JFMulticoforkUniversalOf L) :
    Nonempty (JFMulticoforkPtOf K ≅ JFMulticoforkPtOf L) := by
  obtain ⟨D₁,K⟩ := K
  obtain ⟨D₂,L⟩ := L
  change D₁ = D at hk
  change D₂ = D at hl
  subst D₁ D₂
  exact ⟨Limits.IsColimit.coconePointUniqueUpToIso h.1.some h.2.some⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ D K hk L hl X Y hx hy h
  subst X Y
  exact vertexMulticofork hk hl h⟩

end GapMultiforks.Proofs
