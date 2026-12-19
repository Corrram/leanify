import GapHomologyBoundaryMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomologyBoundaryMaps.Proofs
open GapHomologyBoundaryMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m A h
  exact A.ex.mono_δ A.i A.j A.rel h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m A h
  exact A.ex.epi_δ A.i A.j A.rel h⟩

end GapHomologyBoundaryMaps.Proofs
