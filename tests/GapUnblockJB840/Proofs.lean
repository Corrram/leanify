import GapUnblockJB840.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB840.Proofs
open GapUnblockJB840 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (SSet.horn.IsCompatible.ι_desc z.h z.j z.hj)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact congrArg (fun u => CategoryTheory.CategoryStruct.comp u z.g₀) SSet.horn₂₀.isPushout.w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact congrArg (fun u => CategoryTheory.CategoryStruct.comp u z.g₁) SSet.horn₂₁.isPushout.w⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact congrArg (fun u => CategoryTheory.CategoryStruct.comp u z.g₂) SSet.horn₂₂.isPushout.w⟩

end GapUnblockJB840.Proofs
