import GapUnblockJB911.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB911.Proofs
open GapUnblockJB911 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hb
  let _ := z.hf
  exact z.Z.mem_trivChange_source _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hb
  let _ := z.hf
  exact z.Z.localTrivAsPartialEquiv_trans _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.hb
  let _ := z.hf
  exact FiberBundle.mem_baseSet_trivializationAt _ _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  let _ := z.hb
  let _ := z.hf
  exact FiberBundle.trivialization_mem_atlas _ _ _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z
  let _ := z.hb
  let _ := z.hf
  exact inferInstanceAs (MemTrivializationAtlas (FiberBundle.trivializationAt z.F z.Z.Fiber z.p.1))⟩

end GapUnblockJB911.Proofs
