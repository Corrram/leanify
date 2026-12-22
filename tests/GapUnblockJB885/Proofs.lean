import GapUnblockJB885.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB885.Proofs
open GapUnblockJB885 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  exact SSet.Truncated.HomotopyCategory.functorEquiv.apply_symm_apply z.p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact SSet.Truncated.HomotopyCategory.functorEquiv.symm_apply_apply z.F⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  unfold SSet.Truncated.nerve₂Adj
  rewrite [CategoryTheory.Adjunction.mkOfHomEquiv_homEquiv]
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  exact CategoryTheory.nerve.functorOfNerveMap_nerveFunctor₂_map z.G⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ z
  exact CategoryTheory.nerve.fullyFaithfulNerveFunctor₂.preimage_map _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ z
  rfl⟩

end GapUnblockJB885.Proofs
