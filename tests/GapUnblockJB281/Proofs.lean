import GapUnblockJB281.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB281.Proofs
open GapUnblockJB281 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨K,E,F,G,k,e,ne,ce,f,nf,cf,g,ng,cg,d⟩
  exact ⟨d.hasStrictFDerivAt_leftFun, d.range_leftDeriv⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨K,E,F,G,k,e,ne,ce,f,nf,cf,g,ng,cg,d⟩
  exact ⟨d.hasStrictFDerivAt_rightFun, d.range_rightDeriv⟩⟩

end GapUnblockJB281.Proofs
