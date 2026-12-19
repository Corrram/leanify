import GapUnblockJB1312.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1312.Proofs
open GapUnblockJB1312 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  exact ⟨z.x, z.h, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  exact (z.f.map z.S).smul_mem z.r ⟨z.x, z.h, rfl⟩⟩

end GapUnblockJB1312.Proofs
