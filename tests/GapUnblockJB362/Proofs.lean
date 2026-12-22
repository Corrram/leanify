import GapUnblockJB362.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB362.Proofs
open GapUnblockJB362 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact LinearMap.isSymm_dualProd K p.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  change (p.2.1 + p.2.1) (p.2.2 + p.2.2) - p.2.1 p.2.2 - p.2.1 p.2.2 = p.2.1 p.2.2 + p.2.1 p.2.2
  simp only [LinearMap.add_apply, map_add]
  abel⟩

end GapUnblockJB362.Proofs
