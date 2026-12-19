import GapUnblockJB461.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB461.Proofs
open GapUnblockJB461 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  let _ := p.perf
  exact Module.IsReflexive.of_isPerfPair p.p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  let _ := p.perf
  exact LinearMap.IsPerfectCompl.left_top_iff.mpr rfl⟩

end GapUnblockJB461.Proofs
