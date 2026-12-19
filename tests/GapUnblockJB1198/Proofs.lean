import GapUnblockJB1198.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1198.Proofs
open GapUnblockJB1198 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.h
  exact (PolishSpace.measurableEquivNatBoolOfNotCountable z.large).symm_apply_apply z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.h
  exact (PolishSpace.measurableEquivNatBoolOfNotCountable z.large).measurable⟩

end GapUnblockJB1198.Proofs
