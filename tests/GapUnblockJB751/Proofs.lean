import GapUnblockJB751.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB751.Proofs
open GapUnblockJB751 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.ρ.isSubordinate_toSubordinate p.r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact p.π.isPartition_unionComplToSubordinate p.ρ p.h p.r⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact BoxIntegral.IntegrationParams.toFilteriUnion_congr p.I p.l (p.ρ.iUnion_toSubordinate p.r)⟩

end GapUnblockJB751.Proofs
