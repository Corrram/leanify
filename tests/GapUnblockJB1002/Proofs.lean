import GapUnblockJB1002.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1002.Proofs
open GapUnblockJB1002 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti z.f z.t)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact exteriorPower.alternatingMapLinearEquiv.symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact exteriorPower.zeroEquiv_ιMulti (R := z.R) _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact exteriorPower.oneEquiv_ιMulti (R := z.R) _⟩

end GapUnblockJB1002.Proofs
