import GapUnblockJB1804.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1804.Proofs
open GapUnblockJB1804 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.c
  exact congrArg OrderDual.ofDual ((PrimitiveSpectrum.gi z.gen).choice_eq z.S z.fixed)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.c
  exact (PrimitiveSpectrum.gi z.gen).choice_eq _ _⟩

end GapUnblockJB1804.Proofs
