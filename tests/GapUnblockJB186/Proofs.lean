import GapUnblockJB186.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB186.Proofs
open GapUnblockJB186 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X B
  exact fun i j => ⟨B.2.inf i j, Set.subset_inter (B.2.inf_le_left i j) (B.2.inf_le_right i j)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X i
  exact i.1.2.mem_sets.mpr ⟨i.2, Set.Subset.rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X A x hx
  exact Set.mem_iUnion.mp (A.2.iUnion_eq'.symm ▸ hx : x ∈ ⋃ i, A.2.toFun i)⟩

end GapUnblockJB186.Proofs
