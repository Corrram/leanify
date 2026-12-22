import GapUnblockJB996.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB996.Proofs
open GapUnblockJB996 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w ((CliffordAlgebra.equivEven z.Q).symm_apply_apply _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact CliffordAlgebra.toEven_ι _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact CliffordAlgebra.ofEven_ι _ _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact CliffordAlgebra.coe_toEven_reverse_involute _ _⟩

end GapUnblockJB996.Proofs
