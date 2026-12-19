import GapEnrichedConicalDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnrichedConicalDiagrams.Proofs
open GapEnrichedConicalDiagrams Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  let _ := A.m
  let _ := A.e
  exact (show CategoryTheory.Enriched.HasConicalLimit A.V A.F from h).toHasLimit⟩

end GapEnrichedConicalDiagrams.Proofs
