import GapUnblockJB214.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB214.Proofs
open GapUnblockJB214 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X G
  let := G.fin
  exact Nat.cast_nonneg (G.graph.degree G.point)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro Q _ p
  exact Nat.cast_le.mpr p.p.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro Q _ p
  exact mul_self_nonneg _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro Q _ W v
  rfl⟩

end GapUnblockJB214.Proofs
