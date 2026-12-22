import GapUnblockJB1476.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1476.Proofs
open GapUnblockJB1476 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ts
  let _ := z.tb
  let _ := z.pc
  exact Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, (z.cov.liftHomotopyRel z.F z.he z.h₀ z.h₁).prop z.t y h⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.ts
  let _ := z.tb
  let _ := z.pc
  exact (z.cov.liftHomotopyRel z.F z.he z.h₀ z.h₁).apply_zero⟩

end GapUnblockJB1476.Proofs
