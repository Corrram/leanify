import GapUnblockJB1778.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1778.Proofs
open GapUnblockJB1778 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.lo
  let _ := z.up
  exact congrArg (fun h : Invertible z.A => h.invOf z.i z.j) (Subsingleton.elim _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact congrArg (fun h : Invertible z.D => h.invOf) (Subsingleton.elim _ _)⟩

end GapUnblockJB1778.Proofs
