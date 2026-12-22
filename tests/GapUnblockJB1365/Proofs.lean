import GapUnblockJB1365.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1365.Proofs
open GapUnblockJB1365 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ODE.FunSpace.intervalIntegrable_comp_compProj z.hf z.u z.s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ODE.FunSpace.next_apply₀ z.hf z.hx z.u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact (ODE.FunSpace.next z.hf z.hx z.u).lipschitzWith⟩

end GapUnblockJB1365.Proofs
