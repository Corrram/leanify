import GapUnblockJB164.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB164.Proofs
open GapUnblockJB164 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro Q _ r
  exact fun _ _ f => r.inv' f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro Q _ e
  rcases e with ⟨W,f,x,y,e⟩
  cases e
  exact ⟨_,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ x
  let := x.2.1
  exact one_smul G _⟩

end GapUnblockJB164.Proofs
