import GapUnblockJB1518.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1518.Proofs
open GapUnblockJB1518 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.dec
  ext u
  simp only [Equiv.apply_eq_iff_eq, OnePoint.coe_eq_coe, Set.mem_ofPred_eq, Set.mem_singleton_iff]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  rfl⟩

end GapUnblockJB1518.Proofs
