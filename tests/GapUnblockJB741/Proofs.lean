import GapUnblockJB741.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB741.Proofs
open GapUnblockJB741 Leanify.Types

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
  let e := FiberBundle.homeomorphAt z.F z.E z.b
  exact congrArg (fun x => { z with x := x }) (e.symm_apply_apply z.x)⟩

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
  let e := VectorBundle.continuousLinearEquivAt ℝ z.F z.E z.b
  exact congrArg (fun x => { z with x := x }) (e.symm_apply_apply z.x)⟩

end GapUnblockJB741.Proofs
