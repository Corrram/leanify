import Mathlib.Analysis.Normed.Affine.MazurUlam
import GapUnblockJB29.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB29.Proofs
open GapUnblockJB29 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ Y _ _ f h
  exact ⟨(IsometryEquiv.mk (Equiv.ofBijective f ⟨h.1.injective, h.2⟩) h.1).toRealAffineIsometryEquiv.toAffineIsometry, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ _ Y _ _ f ⟨g, rfl⟩; exact g.isometry⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ f ⟨n, rfl⟩
  exact ⟨{ n with mul_le' := fun x y => (map_mul n x y).le }, rfl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ f ⟨n, rfl⟩ x y; exact map_mul_le_mul n x y⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro G _ H _ _ ⟨φ, rfl⟩ f ⟨n, rfl⟩; exact ⟨n.comp φ, rfl⟩⟩

end GapUnblockJB29.Proofs
