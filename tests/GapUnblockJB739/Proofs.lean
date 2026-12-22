import GapUnblockJB739.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB739.Proofs
open GapUnblockJB739 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact z.I.adic_basis⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.a
  let _ := z.m
  exact z.I.ringFilterBasis.submodulesBasisIsBasis (z.I.adic_module_basis z.M)⟩

end GapUnblockJB739.Proofs
