import GapUnblockJB1494.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1494.Proofs
open GapUnblockJB1494 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.gm
  exact GroupTopology.coinduced_continuous z.f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  let _ := z.gm
  exact @Continuous.isOpen_preimage E E inferInstance (GroupTopology.coinduced z.f).toTopologicalSpace z.f (GroupTopology.coinduced_continuous z.f) z.S⟩

end GapUnblockJB1494.Proofs
