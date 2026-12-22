import GapUnblockJB283.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB283.Proofs
open GapUnblockJB283 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨K,E,F,k,e,me,te,f,mf,tf,T,d⟩
  exact congrArg (fun S : Submodule K F => (⟨F, (S : Set F)⟩ : JBFredholmPartOf)) d.range_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨K,E,F,k,e,me,te,f,mf,tf,T,d⟩ v
  exact congrArg (fun u : E →L[K] F => u v) d.eq_equiv⟩

end GapUnblockJB283.Proofs
