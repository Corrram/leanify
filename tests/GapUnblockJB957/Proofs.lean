import GapUnblockJB957.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB957.Proofs
open GapUnblockJB957 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact AbstractCompletion.compare_coe UniformSpace.Completion.cPkg (AbstractCompletion.ofComplete (α := ℝ)) _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact UniformSpace.Completion.mapEquiv_coe _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ z
  exact UniformSpace.Completion.extension₂_coe_coe z.hg _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ z
  exact UniformSpace.Completion.map₂_coe_coe _ _ _ z.hf⟩

end GapUnblockJB957.Proofs
