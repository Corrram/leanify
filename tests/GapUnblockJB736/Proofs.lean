import GapUnblockJB736.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB736.Proofs
open GapUnblockJB736 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.t
  let _ := z.c
  let _ := z.s
  exact (ContinuousMap.sigmaCodHomeomorph z.X z.Y).symm_apply_apply z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z _ _ _ x
  rfl⟩

end GapUnblockJB736.Proofs
