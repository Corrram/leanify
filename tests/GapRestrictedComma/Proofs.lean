import GapRestrictedComma.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedComma.Proofs
open GapRestrictedComma Leanify.Types CategoryTheory

section
variable {A B C : Type} [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory B]
  [Leanify.Types.SmallCategory C] {F : UFunctorOf A C} {G : UFunctorOf B C}
  {P : Set (ArrowsOf C)} {Q : Set (ArrowsOf A)} {W : Set (ArrowsOf B)} {X Y Z : Comma F G}

def liftComma {f : X ⟶ Y} (h : JFResCommaOf P Q W f) :
    MorphismProperty.Comma.Hom
      (⟨X, h.2.2.1⟩ : (JFMorPropertyOf P).Comma F G (JFMorPropertyOf Q) (JFMorPropertyOf W))
      (⟨Y, h.2.2.2.1⟩ : (JFMorPropertyOf P).Comma F G (JFMorPropertyOf Q) (JFMorPropertyOf W)) :=
  ⟨f, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem compComma {f : X ⟶ Y} {g : Y ⟶ Z} (h : JFResCommaOf P Q W f) (k : JFResCommaOf P Q W g) :
    JFResCommaOf P Q W (f ≫ g) := by
  have hq := h.1
  have hw := h.2.1
  exact ⟨hq, hw, h.2.2.1, k.2.2.2.1,
    (JFMorPropertyOf Q).comp_mem f.left g.left h.2.2.2.2.1 k.2.2.2.2.1,
    (JFMorPropertyOf W).comp_mem f.right g.right h.2.2.2.2.2 k.2.2.2.2.2⟩
end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h k
  exact compComma h k⟩

end GapRestrictedComma.Proofs
