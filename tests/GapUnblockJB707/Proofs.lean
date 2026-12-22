import GapUnblockJB707.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB707.Proofs
open GapUnblockJB707 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  exact Module.Basis.sumQuot_inl z.b z.c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  exact Module.Basis.sumQuot_inr z.b z.c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact (Module.Basis.sumExtend z.h).linearIndependent⟩

end GapUnblockJB707.Proofs
