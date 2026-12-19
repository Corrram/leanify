import GapUnblockJB887.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB887.Proofs
open GapUnblockJB887 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact Homogenization.lift_apply_ofPoint z.f z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact Homogenization.lift_apply_ofVector z.f z.y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact Homogenization.lift_map _ _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  exact Homogenization.congr_symm z.e⟩

end GapUnblockJB887.Proofs
