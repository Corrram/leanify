import GapCartesianSliceComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCartesianSliceComparisons.Proofs
open GapCartesianSliceComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.m
  let _ : CategoryTheory.ChosenPullbacks C := A.h
  exact (CategoryTheory.toOverIsoToOverUnit (C := C)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.m
  let _ : CategoryTheory.ChosenPullbacks C := A.h
  exact (CategoryTheory.toOverPullbackIsoToOver A.f).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  let _ := A.m
  let _ : CategoryTheory.ChosenPullbacks C := A.h
  exact (CategoryTheory.toOverIteratedSliceForwardIsoPullback A.f).hom_inv_id⟩

end GapCartesianSliceComparisons.Proofs
