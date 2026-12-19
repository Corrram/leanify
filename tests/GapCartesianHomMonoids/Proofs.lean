import GapCartesianHomMonoids.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCartesianHomMonoids.Proofs
open GapCartesianHomMonoids Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.c
  let _ := A.d
  let _ := A.m
  let _ := A.h
  exact CategoryTheory.Functor.map_mul A.F A.f A.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.c
  let _ := A.d
  let _ := A.m
  let _ := A.h
  exact CategoryTheory.Functor.map_add' A.F A.f A.g⟩

end GapCartesianHomMonoids.Proofs
