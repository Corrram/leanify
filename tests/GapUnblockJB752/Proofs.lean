import GapUnblockJB752.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB752.Proofs
open GapUnblockJB752 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact tensorIteratedFDerivTwo_eq_iteratedFDeriv p.f p.x p.a p.b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact tensorIteratedFDerivWithinTwo_eq_iteratedFDerivWithin p.f p.hs.uniqueDiffOn p.hx p.a p.b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact p.hf.contDiffPointwiseHolderAt (k := 1) (by norm_num) 1⟩

end GapUnblockJB752.Proofs
