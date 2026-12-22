import GapUnblockJB1240.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1240.Proofs
open GapUnblockJB1240 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg (fun m : ℤ => (m : ℝ)) (FixedDetMatrices.reduce z.A).2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact FixedDetMatrices.reduce_reduceStep z.h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (Leanify.Types.JBModularTerminal z.A).2⟩

end GapUnblockJB1240.Proofs
