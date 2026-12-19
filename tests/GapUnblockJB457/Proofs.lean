import GapUnblockJB457.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB457.Proofs
open GapUnblockJB457 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.fine₁.disjUnion p.fine₂ p.disj⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact BoxIntegral.TaggedPrepartition.iUnion_disjUnion p.disj⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact p.fine.infPrepartition p.ρ⟩

end GapUnblockJB457.Proofs
