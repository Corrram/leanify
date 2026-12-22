import GapLimitPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLimitPresentations.Proofs
open GapLimitPresentations Leanify.Types CategoryTheory

theorem limitMonotone {C : Type} [Leanify.Types.SmallCategory C] {J : JFCatSmallOf}
    {X : C} {P Q : Set C} (h : JFDDLimitShapeOf J P X) (k : P ⊆ Q) :
    JFDDLimitShapeOf J Q X := ⟨h.some.ofLE (fun _ hx => k hx)⟩

theorem colimitMonotone {C : Type} [Leanify.Types.SmallCategory C] {J : JFCatSmallOf}
    {X : C} {P Q : Set C} (h : JFDDColimitShapeOf J P X) (k : P ⊆ Q) :
    JFDDColimitShapeOf J Q X := ⟨h.some.ofLE (fun _ hx => k hx)⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact limitMonotone h.1 h.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact colimitMonotone h.1 h.2⟩

end GapLimitPresentations.Proofs
