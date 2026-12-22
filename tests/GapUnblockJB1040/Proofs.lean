import GapUnblockJB1040.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1040.Proofs
open GapUnblockJB1040 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  exact (AddCircle.openPartialHomeomorphCoe z.p z.a).left_inv z.t.property⟩

end GapUnblockJB1040.Proofs
