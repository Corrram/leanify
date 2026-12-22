import GapUnblockJB310.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB310.Proofs
open GapUnblockJB310 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact congrArg (fun v => (⟨p.1,v⟩ : JBOneTruncVertexOf)) (p.2.2.1.arrow_src p.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (fun v => (⟨p.1,v⟩ : JBOneTruncVertexOf)) (p.2.2.1.arrow_tgt p.2.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro e h
  exact h⟩

end GapUnblockJB310.Proofs
