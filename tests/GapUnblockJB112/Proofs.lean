import GapUnblockJB112.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB112.Proofs
open GapUnblockJB112 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f h
  exact h.specialization_monotone⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ S h
  exact (_root_.Topology.WithGeneratedByTopology.continuous_equiv (X := fun _ : Unit => ℝ) (Y := X)).isOpen_preimage _ h⟩

end GapUnblockJB112.Proofs
