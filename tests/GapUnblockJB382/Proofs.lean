import GapUnblockJB382.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB382.Proofs
open GapUnblockJB382 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact p.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact congrArg (Sigma.mk p.1) (stereo_right_inv (norm_eq_of_mem_sphere p.1) p.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  apply congrArg (Sigma.mk p.1)
  exact Subtype.ext (stereo_left_inv (norm_eq_of_mem_sphere p.1) (x := p.2.1) (fun h => p.2.2 (Subtype.ext h)))⟩

end GapUnblockJB382.Proofs
