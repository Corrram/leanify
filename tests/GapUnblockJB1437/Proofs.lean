import GapUnblockJB1437.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1437.Proofs
open GapUnblockJB1437 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.f.toAddMonoidHom.completion_coe z.f.continuous z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact z.f.toAddMonoidHom.continuous_completion z.f.continuous⟩

end GapUnblockJB1437.Proofs
