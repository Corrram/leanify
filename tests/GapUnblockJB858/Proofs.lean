import GapUnblockJB858.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB858.Proofs
open GapUnblockJB858 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.h
  exact congrArg z.w (SSet.Subcomplex.Pairing.RankFunction.mapN_type₂ z.f z.c)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.h
  exact SSet.Subcomplex.Pairing.RankFunction.mapN_type₁ z.f z.c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.h
  exact z.c.range_map⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  rfl⟩

end GapUnblockJB858.Proofs
