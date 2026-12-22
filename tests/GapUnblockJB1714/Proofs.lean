import GapUnblockJB1714.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1714.Proofs
open GapUnblockJB1714 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  exact (HomotopicalAlgebra.BifibrantObject.strictUniversalPropertyFixedTargetToHoCat (C := z.C) (D := z.D)).fac z.F z.h⟩

end GapUnblockJB1714.Proofs
