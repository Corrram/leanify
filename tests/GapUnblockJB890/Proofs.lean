import GapUnblockJB890.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB890.Proofs
open GapUnblockJB890 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact BoxIntegral.IntegrationParams.isoProd.monotone z.h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact BoxIntegral.IntegrationParams.equivProd.symm_apply_apply _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact BoxIntegral.IntegrationParams.toFilterDistortion_mono z.I z.h le_rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact BoxIntegral.IntegrationParams.toFilter_mono z.I z.h⟩

end GapUnblockJB890.Proofs
