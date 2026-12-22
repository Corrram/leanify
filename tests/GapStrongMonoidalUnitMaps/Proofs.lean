import GapStrongMonoidalUnitMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStrongMonoidalUnitMaps.Proofs
open GapStrongMonoidalUnitMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a S
  let _ := S.m
  let _ := S.h
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Functor.Monoidal.εIso S.F).hom)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c a S
  let _ := S.m
  let _ := S.h
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Functor.Monoidal.εIso S.F).inv)⟩

end GapStrongMonoidalUnitMaps.Proofs
