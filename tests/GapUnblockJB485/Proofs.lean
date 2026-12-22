import GapUnblockJB485.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB485.Proofs
open GapUnblockJB485 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := p.m) (f := p.f) (x := p.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact SchwartzMap.tsupport_iteratedLineDerivOp_subset p.m p.f⟩

end GapUnblockJB485.Proofs
