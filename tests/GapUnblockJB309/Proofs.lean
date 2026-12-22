import GapUnblockJB309.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB309.Proofs
open GapUnblockJB309 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X e _
  exact congrArg (fun x => (⟨e.1,SSet.Truncated.HomotopyCategory.mk x⟩ : JBHoVertexOf)) e.2.2.2.src_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X T _
  exact congrArg (Sigma.mk T.1) T.2.2.2.2.2.2.2.d₁⟩

end GapUnblockJB309.Proofs
