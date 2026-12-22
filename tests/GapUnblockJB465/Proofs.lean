import GapUnblockJB465.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB465.Proofs
open GapUnblockJB465 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.inv
  let _ := p.compat
  exact congrArg (fun x : p.M => {p with x := x}) (realPart_add_I_smul_imaginaryPart p.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.inv
  let _ := p.compat
  exact congrArg (fun y : selfAdjoint p.M => {p with x := y.val}) (imaginaryPart_I_smul p.x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let _ := p.inv
  let _ := p.compat
  exact (imaginaryPart p.x).property⟩

end GapUnblockJB465.Proofs
