import GapUnblockJB1495.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1495.Proofs
open GapUnblockJB1495 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ga
  exact AddGroupTopology.coinduced_continuous z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.ga
  exact @Continuous.isOpen_preimage E E inferInstance (AddGroupTopology.coinduced z.f).toTopologicalSpace z.f (AddGroupTopology.coinduced_continuous z.f) z.S⟩

end GapUnblockJB1495.Proofs
