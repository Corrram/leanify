import GapUnblockJB1462.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1462.Proofs
open GapUnblockJB1462 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  exact (GromovHausdorff.isometry_optimalGHInjl _ _).dist_eq _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  exact (GromovHausdorff.isometry_optimalGHInjr _ _).dist_eq _ _⟩

end GapUnblockJB1462.Proofs
