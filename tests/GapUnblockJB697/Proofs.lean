import GapUnblockJB697.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB697.Proofs
open GapUnblockJB697 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact z.P.corootForm_apply_apply z.x z.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  exact z.P.corootSpan_mem_invtSubmodule_coreflection z.i⟩

end GapUnblockJB697.Proofs
