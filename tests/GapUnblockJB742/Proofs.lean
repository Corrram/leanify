import GapUnblockJB742.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB742.Proofs
open GapUnblockJB742 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.tB
  let _ := z.mF
  let _ := z.nF
  let _ := z.a
  let _ := z.m
  let _ := z.tE
  let _ := z.tT
  let _ := z.fb
  let _ := z.vb
  have h := FiberBundle.mem_baseSet_trivializationAt z.F z.E z.b
  exact ContinuousLinearMap.inCoordinates_eq (ϕ := z.f) h h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.tB
  let _ := z.mF
  let _ := z.nF
  let _ := z.a
  let _ := z.m
  let _ := z.tE
  let _ := z.tT
  let _ := z.fb
  let _ := z.vb
  have h := FiberBundle.mem_baseSet_trivializationAt z.F z.E z.b
  exact ContinuousAlternatingMap.inCoordinates_eq z.F z.F (ϕ := z.g) h h⟩

end GapUnblockJB742.Proofs
