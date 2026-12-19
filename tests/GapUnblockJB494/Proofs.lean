import GapUnblockJB494.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB494.Proofs
open GapUnblockJB494 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ p
  let _ := p.cop
  exact (AlgebraicTopology.DoldKan.N₁Γ₀.app p.K).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ p
  let _ := p.cop
  exact (AlgebraicTopology.DoldKan.N₂Γ₂ToKaroubiIso.app p.K).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ p
  let _ := p.cop
  exact (AlgebraicTopology.DoldKan.N₂Γ₂.app p.K).isIso_hom⟩

end GapUnblockJB494.Proofs
