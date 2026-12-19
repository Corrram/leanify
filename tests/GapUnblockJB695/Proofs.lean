import GapUnblockJB695.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB695.Proofs
open GapUnblockJB695 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.add
  let _ := z.modu
  exact z.h.regular⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.add
  let _ := z.modu
  exact LinearMap.IsReflective.apply_self_mul_coroot_apply z.B z.h⟩

end GapUnblockJB695.Proofs
