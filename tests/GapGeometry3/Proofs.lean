import GapGeometry3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGeometry3.Proofs
open GapGeometry3 Leanify.Types
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ A hA B hB; exact EuclideanGeometry.Cospherical.subset hB hA⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ x; exact EuclideanGeometry.cospherical_singleton x⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ A hA; exact hA.Cospherical⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ A hA B hB; exact EuclideanGeometry.Concyclic.subset hB hA⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ x; exact EuclideanGeometry.concyclic_singleton x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ x y z h; exact Sbtw.wbtw h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ x y z h; exact Wbtw.symm h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ _ x y z h; exact Sbtw.symm h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ x y; exact wbtw_self_left ℝ x y⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ x y z h; exact Sbtw.ne_left h⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ x y; exact affineSegment_comm ℝ x y⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ c r; exact EuclideanGeometry.inversion_self c r⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ _ c x; exact EuclideanGeometry.inversion_zero_radius c x⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ _ x; exact tangentConeAt_univ⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ x; exact posTangentConeAt_univ⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ Y _ _ f hf x; exact hf x⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _ f hf; have : f = id := funext hf; subst this; exact conformal_id⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ _ Y _ _ f hf; exact hf.1.continuous⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ Y _ y f hf; have : f = fun _ => y := funext hf; subst this; exact Diffeology.dSmooth_const⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ f hf; have : f = id := funext hf; subst this; exact Diffeology.dSmooth_id⟩

end GapGeometry3.Proofs
