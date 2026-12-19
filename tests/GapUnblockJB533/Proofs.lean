import GapUnblockJB533.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB533.Proofs
open GapUnblockJB533 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact (p.B.le_flip_dualSubmodule).mpr le_rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact (p.B.flip.le_flip_dualSubmodule).mpr le_rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact p.B.dualSubmoduleToDual_injective p.hB p.N p.hN⟩

end GapUnblockJB533.Proofs
