import GapUnblockJB479.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB479.Proofs
open GapUnblockJB479 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact congrArg (fun x => (⟨p.I,p.J,p.N,p.M,x⟩ : JBJointMultiOf R)) (MultilinearMap.uncurrySum_currySum p.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ p c
  rfl⟩

end GapUnblockJB479.Proofs
