import GapRestrictedSlices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedSlices.Proofs
open GapRestrictedSlices Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C] {X : C} {P Q : Set (ArrowsOf C)} {A B D : Over X}

def liftOver {f : A ⟶ B} (h : JFResOverOf P Q f) :
    MorphismProperty.Comma.Hom
      (⟨A, h.2.1⟩ : (JFMorPropertyOf P).Over (JFMorPropertyOf Q) X)
      (⟨B, h.2.2.1⟩ : (JFMorPropertyOf P).Over (JFMorPropertyOf Q) X) :=
  ⟨f, h.2.2.2, trivial⟩

theorem compOver {f : A ⟶ B} {g : B ⟶ D} (h : JFResOverOf P Q f) (k : JFResOverOf P Q g) :
    JFResOverOf P Q (f ≫ g) := by
  have hm := h.1
  exact ⟨hm, h.2.1, k.2.2.1, (JFMorPropertyOf Q).comp_mem f.left g.left h.2.2.2 k.2.2.2⟩
end

section
variable {C : Type} [Leanify.Types.SmallCategory C] {X : C} {P Q : Set (ArrowsOf C)} {A B D : Under X}

def liftUnder {f : A ⟶ B} (h : JFResUnderOf P Q f) :
    MorphismProperty.Comma.Hom
      (⟨A, h.2.1⟩ : (JFMorPropertyOf P).Under (JFMorPropertyOf Q) X)
      (⟨B, h.2.2.1⟩ : (JFMorPropertyOf P).Under (JFMorPropertyOf Q) X) :=
  ⟨f, trivial, h.2.2.2⟩

theorem compUnder {f : A ⟶ B} {g : B ⟶ D} (h : JFResUnderOf P Q f) (k : JFResUnderOf P Q g) :
    JFResUnderOf P Q (f ≫ g) := by
  have hm := h.1
  exact ⟨hm, h.2.1, k.2.2.1, (JFMorPropertyOf Q).comp_mem f.right g.right h.2.2.2 k.2.2.2⟩
end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h k
  exact compOver h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h k
  exact compUnder h k⟩

end GapRestrictedSlices.Proofs
