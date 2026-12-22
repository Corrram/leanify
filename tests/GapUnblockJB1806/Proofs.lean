import GapUnblockJB1806.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1806.Proofs
open GapUnblockJB1806 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v ((ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d_mul z.b z.c)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d_add _ _⟩

end GapUnblockJB1806.Proofs
