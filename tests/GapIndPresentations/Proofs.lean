import GapIndPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIndPresentations.Proofs
open GapIndPresentations Leanify.Types CategoryTheory

theorem filteredNonempty {C : Type} [Leanify.Types.SmallCategory C] (P : JFPrFilteredOf C) :
    JFCatHasObjOf (JFPrFilteredIndexOf P) := P.2.hI.nonempty

theorem parallelNonempty {C : Type} [Leanify.Types.SmallCategory C] (P : JFPrParallelOf C) :
    JFCatHasObjOf (JFPrPairIndexOf P) := P.2.2.2.2.hI.nonempty

theorem indexSection {C : Type} [Leanify.Types.SmallCategory C] {X : JFPrIndOf C}
    {P : JFPrFilteredOf C} (i : JFPrIndexOf C) (h : JFPrFilteredForOf X P) (k : JFPrIndexForOf P i) :
    JFPrIndValueOf (JFPrIndexTermOf i) X := by
  change P.1 = X at h
  change i.1 = P at k
  rw [← h, ← k]
  exact ⟨(i.1.2.ι.app i.2).app (Opposite.op (i.1.2.F.obj i.2)) (𝟙 _)⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply filteredNonempty⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply parallelNonempty⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h i k Y e
  subst Y
  exact indexSection i h k⟩

end GapIndPresentations.Proofs
