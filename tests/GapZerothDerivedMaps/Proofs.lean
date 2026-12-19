import GapZerothDerivedMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapZerothDerivedMaps.Proofs
open GapZerothDerivedMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a A h
  let _ := A.ab
  let _ := A.res
  let _ := A.add
  let _ : CategoryTheory.Limits.PreservesFiniteColimits A.F := h
  exact (inferInstance : CategoryTheory.IsIso (A.F.fromLeftDerivedZero.app A.X))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c a A h
  let _ := A.ab
  let _ := A.res
  let _ := A.add
  let _ : CategoryTheory.Limits.PreservesFiniteLimits A.F := h
  exact (inferInstance : CategoryTheory.IsIso (A.F.toRightDerivedZero.app A.X))⟩

end GapZerothDerivedMaps.Proofs
