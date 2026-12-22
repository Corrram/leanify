import GapUnblockJB1247.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1247.Proofs
open GapUnblockJB1247 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ z
  let _ := z.ne
  let _ := z.ag
  let _ := z.mo
  let _ := z.h.toRingFilterBasis.topology
  exact ⟨z.i, rfl⟩⟩

end GapUnblockJB1247.Proofs
