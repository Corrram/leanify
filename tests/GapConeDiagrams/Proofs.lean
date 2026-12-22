import GapConeDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConeDiagrams.Proofs
open GapConeDiagrams Leanify.Types CategoryTheory

theorem coneComp {C : Type} [Leanify.Types.SmallCategory C] (D : JFSVtConesOf C) :
    JFSVtConesCompOf D := fun _ _ _ f g => D.2.2.2.comp f g
theorem coconeComp {C : Type} [Leanify.Types.SmallCategory C] (D : JFSVtCoconesOf C) :
    JFSVtCoconesCompOf D := fun _ _ _ f g => D.2.2.2.comp f g
theorem apex {C : Type} [Leanify.Types.SmallCategory C] (f : JFSVtBiconeHomOf C)
    (h : JFSVtLeftOf (JFSVtTargetOf f)) : JFSVtLeftOf (JFSVtSourceOf f) := by
  rcases f with ⟨X,Y,f⟩
  change Y = CategoryTheory.Bicone.left at h
  subst Y
  cases f
  rfl
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply coneComp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply coconeComp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  rcases h with ⟨rfl,rfl,h⟩
  exact apex _ h⟩

end GapConeDiagrams.Proofs
