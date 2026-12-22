import GapUnblockJB839.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB839.Proofs
open GapUnblockJB839 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (SSet.PtSimplex.MulStruct.op z.m (j := z.i.rev) rfl).δ_succ_castSucc_map⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (SSet.PtSimplex.MulStruct.unop (f := z.f) (g := z.g) (fg := z.h) (SSet.PtSimplex.MulStruct.op z.m (j := z.i.rev) rfl) (j := z.i) (Fin.rev_rev _)).δ_succ_castSucc_map⟩

end GapUnblockJB839.Proofs
