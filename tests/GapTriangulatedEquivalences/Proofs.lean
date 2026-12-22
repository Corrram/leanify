import GapTriangulatedEquivalences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTriangulatedEquivalences.Proofs
open GapTriangulatedEquivalences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a z t A h
  let _ := A.cat
  let _ := A.a
  let _ := A.z
  let _ := A.t
  let _ := A.f
  let _ := A.g
  let _ := A.e
  exact CategoryTheory.Equivalence.IsTriangulated.mk' A.E h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c a z t A h
  let _ := A.cat
  let _ := A.a
  let _ := A.z
  let _ := A.t
  let _ := A.f
  let _ := A.g
  let _ := A.e
  exact CategoryTheory.Equivalence.IsTriangulated.mk'' A.E h⟩

end GapTriangulatedEquivalences.Proofs
