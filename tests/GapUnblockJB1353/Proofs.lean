import GapUnblockJB1353.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1353.Proofs
open GapUnblockJB1353 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact AddCircle.toCircle_addChar.map_add_eq_mul _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Circle.norm_coe _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  change (AddCircle.homeomorphCircle z.h).symm (AddCircle.toCircle (z.x : AddCircle z.T)) = _
  rw [← AddCircle.homeomorphCircle_apply z.h, Homeomorph.symm_apply_apply]⟩

end GapUnblockJB1353.Proofs
