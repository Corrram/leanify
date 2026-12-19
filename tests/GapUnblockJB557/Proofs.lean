import GapUnblockJB557.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB557.Proofs
open GapUnblockJB557 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact (JBWeightedConnectionOf E p).D.isCovariantDerivativeOn⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact (JBFiniteConnectionOf E p).D.isCovariantDerivativeOn⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact (JBFiniteConnectionOf E p).D.zero⟩

end GapUnblockJB557.Proofs
