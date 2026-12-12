import GapTensorTN1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTensorTN1.Proofs
open GapTensorTN1 Leanify.Types

/-- A map between two modules over an algebra that is additive and commutes with the scalars of
the algebra (`f (b m + p) = b f(m) + f(p)`) maps `0` to `0`, commutes with the scalars, and is
linear over the ring where both modules have compatible scalars. -/
theorem tnZero {A M P : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] (f : M → P)
    (hf : ∀ (b : A) (m p : M), f (b • m + p) = b • f m + f p) : f 0 = 0 := by
  simpa using hf 1 0 0

theorem tnSmul {A M P : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] (f : M → P)
    (hf : ∀ (b : A) (m p : M), f (b • m + p) = b • f m + f p) (b : A) (m : M) : f (b • m) = b • f m := by
  simpa [tnZero f hf] using hf b m 0

theorem tnLin {R A M P : Type} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
    (f : M → P) (hf : ∀ (b : A) (m p : M), f (b • m + p) = b • f m + f p) : IsLinearMap R f := by
  refine ⟨fun x y => by simpa using hf 1 x y, fun r x => ?_⟩
  have h := tnSmul f hf (r • (1 : A)) x
  simpa [smul_assoc] using h

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ A _ _ M _ _ _ _ r a m; exact smul_assoc r a m⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ A _ _ M _ _ _ _ r m e he; subst he; rw [smul_assoc, one_smul]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ A _ _ M _ _ _ _; exact inferInstance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp [TensorProduct.smul_tmul']⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact smul_add _ _ _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact smul_assoc _ _ _⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; assumption, by
  unfold claim6; intro R _ A _ _ M _ _ _ _ N _ _ Q _ _ g hg h a t hh; subst hh; simp only [hg, ↓reduceDIte]
  change (LinearMap.lTensor M (IsLinearMap.mk' g hg)) (a • t) = a • (LinearMap.lTensor M (IsLinearMap.mk' g hg)) t
  induction t with
  | tmul m n => simp only [TensorProduct.smul_tmul', LinearMap.lTensor_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro R _ A _ _ M _ _ _ _ N _ _ P _ _ _ _ p q w k hp; exact tnLin p hp, by
  unfold claim7; intro R _ A _ _ M _ _ _ _ N _ _ P _ _ _ _ f h a t hf hh; subst hh; simp only [tnLin f hf, ↓reduceDIte]
  change (LinearMap.rTensor N (IsLinearMap.mk' f (tnLin f hf))) (a • t) =
    a • (LinearMap.rTensor N (IsLinearMap.mk' f (tnLin f hf))) t
  induction t with
  | tmul m n => simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, IsLinearMap.mk'_apply, tnSmul f hf]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro R _ A _ _ M _ _ _ _ N _ _ P _ _ _ _ Q _ _ p q k m v1 hq hp; exact ⟨hq, tnLin p hp⟩, by
  unfold claim8; intro R _ A _ _ M _ _ _ _ N _ _ P _ _ _ _ Q _ _ f g h a t hg hf hh; subst hh
  simp only [tnLin f hf, hg, and_self, ↓reduceDIte]
  change (TensorProduct.map (IsLinearMap.mk' f (tnLin f hf)) (IsLinearMap.mk' g hg)) (a • t) =
    a • (TensorProduct.map (IsLinearMap.mk' f (tnLin f hf)) (IsLinearMap.mk' g hg)) t
  induction t with
  | tmul m n => simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, IsLinearMap.mk'_apply, tnSmul f hf]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro R _ A _ _ M _ _ _ _ N _ _ P _ _ _ _ Q _ _ p q k hq hp _; exact ⟨hq, tnLin p hp⟩, by
  unfold claim9; intro R _ A _ _ M _ _ _ _ N _ _ P _ _ _ _ Q _ _ f g h hg hf hb hh; subst hh
  simp only [tnLin f hf, hg, and_self, ↓reduceDIte]
  change Function.Bijective (TensorProduct.map (IsLinearMap.mk' f (tnLin f hf)) (IsLinearMap.mk' g hg))
  have heq : ((TensorProduct.congr (LinearEquiv.ofBijective (IsLinearMap.mk' f (tnLin f hf)) hb.1)
      (LinearEquiv.ofBijective (IsLinearMap.mk' g hg) hb.2) : _ ≃ₗ[R] _) : _ →ₗ[R] _) =
      TensorProduct.map (IsLinearMap.mk' f (tnLin f hf)) (IsLinearMap.mk' g hg) :=
    TensorProduct.ext' fun m n => rfl
  have hbij := (TensorProduct.congr (LinearEquiv.ofBijective (IsLinearMap.mk' f (tnLin f hf)) hb.1)
      (LinearEquiv.ofBijective (IsLinearMap.mk' g hg) hb.2)).bijective
  rwa [← LinearEquiv.coe_coe, heq] at hbij⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ A _ _ M _ _ _ _ a t s hs; subst hs
  change (TensorProduct.rid R M) (a • t) = a • (TensorProduct.rid R M) t
  induction t with
  | tmul m r => rw [TensorProduct.smul_tmul', TensorProduct.rid_tmul, TensorProduct.rid_tmul, smul_comm]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; simp [TensorProduct.smul_tmul']⟩
end GapTensorTN1.Proofs
