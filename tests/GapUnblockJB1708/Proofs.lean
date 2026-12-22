import GapUnblockJB1708.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1708.Proofs
open GapUnblockJB1708 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.h
  exact congrArg z.v (TopPair.HomologyPretheory.map_eq_of_homotopy z.H z.F z.n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.h
  exact TopPair.HomologyPretheory.map_eq_of_homotopy z.H z.F z.n⟩

end GapUnblockJB1708.Proofs
