import GapUnblockJB307.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB307.Proofs
open GapUnblockJB307 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨P,x⟩
  exact congrArg (Sigma.mk P) (P.2.p.apply_symm_apply x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨P,x⟩
  exact congrArg (Sigma.mk P) (P.2.p.symm_apply_apply x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro i
  exact i.1.2.nonDegenerate₂ i.2⟩

end GapUnblockJB307.Proofs
