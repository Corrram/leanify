import GapUnblockJB128.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB128.Proofs
open GapUnblockJB128 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D
  exact fun _ _ _ hs ht => D.isCovariantDerivativeOnUniv.add hs ht⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro s
  exact s.contMDiff_toFun.continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro D
  exact map_zero D⟩

end GapUnblockJB128.Proofs
