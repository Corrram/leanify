import GapUnblockJB359.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB359.Proofs
open GapUnblockJB359 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p W h
  exact (Subspace.dualAnnihilatorGci K p.1).l_injective h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  let := p.2
  exact Subspace.dualAnnihilator_dualAnnihilator_eq p.1.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  rfl⟩

end GapUnblockJB359.Proofs
