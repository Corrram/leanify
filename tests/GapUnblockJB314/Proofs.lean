import GapUnblockJB314.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB314.Proofs
open GapUnblockJB314 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p H _
  exact congrArg (fun f => (⟨H.1.1.1,H.1.2.1.1,f⟩ : JBSimplicialArrowOf)) H.2.2.2.h₀⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p H _
  exact congrArg (fun f => (⟨H.1.1.1,H.1.2.1.1,f⟩ : JBSimplicialArrowOf)) H.2.2.2.h₁⟩

end GapUnblockJB314.Proofs
