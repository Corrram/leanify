import GapUnblockJB487.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB487.Proofs
open GapUnblockJB487 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact congrArg (fun x => (⟨p.G,p.P,x⟩ : JBProfTestOf)) ((ProfiniteGrp.ProfiniteCompletion.homEquiv p.G p.P).apply_symm_apply p.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (fun x => (⟨p.G,p.P,x⟩ : JBProfExtensionOf)) ((ProfiniteGrp.ProfiniteCompletion.homEquiv p.G p.P).symm_apply_apply p.f)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  rfl⟩

end GapUnblockJB487.Proofs
