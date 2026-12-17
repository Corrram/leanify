import GapHypercoverRefinements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHypercoverRefinements.Proofs
open GapHypercoverRefinements Leanify.Types CategoryTheory

theorem composites {C : Type} [Leanify.Types.SmallCategory C] (i : JFHyperOverlapOf C) :
    JFHyperFirstOf i = JFHyperSecondOf i := i.1.2.w i.2.2

theorem homotopyMono {C : Type} [Leanify.Types.SmallCategory C]
    (H : JFHyperHomotopyOf C) (h : JFHyperRefMonoOf (JFHyperFirstRefOf H)) :
    JFHyperMonoOf H := by
  intro i
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ (h i) (H.2.2.2.2.2.wl i)

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply composites⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i H _ h i
  exact homotopyMono H h i⟩

end GapHypercoverRefinements.Proofs
