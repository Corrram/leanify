import GapUnblockJB375.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB375.Proofs
open GapUnblockJB375 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact GenLoop.currySum_apply_inl_inr p.1 p.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p u v
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  exact congrArg (fun (f : ↥(GenLoop (Fin p.2.1 ⊕ Fin p.2.2.1) X p.1)) => (⟨p.1,p.2.1,p.2.2.1,f⟩ : JBCubicalBlocksOf X)) ((GenLoop.genLoopGenLoopEquiv p.1).apply_symm_apply p.2.2.2)⟩

end GapUnblockJB375.Proofs
