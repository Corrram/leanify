import GapSetLimits.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetLimits.Proofs
open GapSetLimits Leanify.Types CategoryTheory

theorem coordinates {C : Type} [Leanify.Types.SmallCategory C] {x y : JFDDSetLimitOf C}
    (h : JFDDCoordinatesOf y x) : x = y := by
  obtain ⟨F,x⟩ := x
  obtain ⟨G,y⟩ := y
  obtain ⟨e,h⟩ := h
  change G = F at e
  subst G
  have eq : x = y := Limits.Types.limit_ext _ _ _ h
  rw [eq]

theorem represented {C : Type} [Leanify.Types.SmallCategory C] (x : JFDDSetColimitOf C) :
    JFDDRepresentedOf x := Limits.Types.jointly_surjective' x.2

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact coordinates h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply represented⟩

end GapSetLimits.Proofs
