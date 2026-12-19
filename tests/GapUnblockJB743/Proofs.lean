import GapUnblockJB743.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB743.Proofs
open GapUnblockJB743 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrFun Complex.regularizedHGFun_zero_zero z.z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  simp [Complex.regularizedHGFunCoeff]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact z.h.tendsto_norm⟩

end GapUnblockJB743.Proofs
