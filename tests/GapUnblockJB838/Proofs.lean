import GapUnblockJB838.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB838.Proofs
open GapUnblockJB838 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (SSet.Edge.tgt_eq (SSet.PtSimplex.RelStruct₀.equiv₀ z.r)).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Equiv.symm_apply_apply _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (SSet.PtSimplex.opEquiv (X := z.X) (n := z.n) (x := z.x)).apply_symm_apply _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  rfl⟩

end GapUnblockJB838.Proofs
