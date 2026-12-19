import GapUnblockJB1732.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1732.Proofs
open GapUnblockJB1732 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.h
  exact congrArg z.v (CategoryTheory.Limits.IsTerminal.hom_ext (CategoryTheory.SimplicialObject.IsCoskeletal.isUniversalOfIsRightKanExtension z.X z.n) _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.h
  exact CategoryTheory.Limits.IsTerminal.hom_ext (CategoryTheory.SimplicialObject.IsCoskeletal.isUniversalOfIsRightKanExtension z.X z.n) _ _⟩

end GapUnblockJB1732.Proofs
