import GapUnblockJB1483.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1483.Proofs
open GapUnblockJB1483 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ : Nonempty z.S := ⟨z.x⟩
  exact (z.e.affineSubspaceMap z.S).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ : Nonempty z.S := ⟨z.x⟩
  exact (z.e.affineSubspaceMap z.S).continuous⟩

end GapUnblockJB1483.Proofs
