import GapUnblockJB293.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB293.Proofs
open GapUnblockJB293 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X
  let := X.fintype
  exact Set.toFinite _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X
  let := X.fintype
  exact Nat.cast_nonneg _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X x
  let := X.str
  exact Bornology.isBounded_singleton⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X a b
  exact mul_comm a b⟩

end GapUnblockJB293.Proofs
