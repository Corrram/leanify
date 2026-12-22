import GapUnblockJB504.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB504.Proofs
open GapUnblockJB504 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.law.covariance_eval p.s p.t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact p.law.shift p.s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact p.law.hasIndepIncrements⟩

end GapUnblockJB504.Proofs
