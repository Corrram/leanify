import GapScalars.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapScalars.Proofs
open GapScalars Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ A _ _ M _ _ _ r a m h; have : IsScalarTower R A M := h; exact smul_assoc r a m⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ A _ _ M _ _ _ r a m h; have : SMulCommClass R A M := h; exact smul_comm r a m⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ A _ _ M _ _ _ r m; exact smul_add r m m⟩
end GapScalars.Proofs
