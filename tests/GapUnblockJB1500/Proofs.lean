import GapUnblockJB1500.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1500.Proofs
open GapUnblockJB1500 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.u
  let _ := z.mul
  let _ := z.add
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.u
  let _ := z.mul
  let _ := z.add
  exact (ContinuousMulEquiv.ofUnique (M := E) (N := E)).symm.continuous⟩

end GapUnblockJB1500.Proofs
