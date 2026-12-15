import GapUnblockJB3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB3.Proofs
open GapUnblockJB3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact fun x h => Real.Angle.toReal_coe_eq_self_iff.2 h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro x y h; subst h; rw [Real.Angle.sin_toReal, Real.Angle.sin_coe]⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro x y h; subst h; exact Real.Angle.coe_toReal _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro x y h; simpa using congrArg Real.Angle.cos h⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun E _ _ _ y z h => ⟨h, h⟩, by
  unfold claim4; intro E _ _ _ p q _; simp [JBOangleAux]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun E _ _ _ y z h s hs _ => ⟨⟨h, hs⟩, fun _ _ => ⟨hs, h⟩⟩, by
  unfold claim5; intro E _ _ i p q _ r _ a ha b hb; subst ha hb
  have : Fact (Module.finrank ℝ E = 2) := ⟨i.dim⟩
  let _ : Module.Oriented ℝ E (Fin 2) := ⟨i.orientation⟩
  rw [Real.Angle.coe_neg, Real.Angle.coe_toReal, Real.Angle.coe_toReal]
  exact EuclideanGeometry.oangle_rev p q r⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; exact fun V _ _ P _ _ c r p A ⟨K, hK, h⟩ => ⟨K, hK, h.isTangent⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro E _ _ c r p A ⟨K, rfl, h⟩; exact h.mem_space⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro E _ _ c r p A ⟨K, rfl, h⟩; rw [← dist_eq_norm]; exact h.mem_sphere⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; exact fun V _ _ P _ _ c r p q h => h.symm⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro E _ _ c r p q h; rw [← dist_eq_norm]; exact h.dist_left_right⟩
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; exact fun V _ _ P _ _ z s t h _ _ => h, by
  unfold claim11; intro V _ _ P _ _ c r p _ A hA; rw [hA]; exact EuclideanGeometry.Sphere.self_mem_orthRadius _ _⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; exact fun E _ _ y z s h _ _ => h.1, by
  unfold claim12; intro E _ _ c r p hp A hA
  refine ⟨EuclideanGeometry.Sphere.orthRadius ⟨c, r⟩ p, (Set.ext hA).symm, EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem.2 ?_⟩
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm]; exact hp.2⟩
theorem proof13 : obligation13 := ⟨by
  unfold meaningful13; exact fun E _ _ y z hz s hs t ht a => ⟨fun _ => ⟨hs, hz⟩, fun _ _ _ => ⟨ht, hz⟩⟩, by
  unfold claim13; intro E _ _ c r hr p hp q hq A hA B hB h
  exact (hB p).2 ((EuclideanGeometry.Sphere.mem_polar_iff_mem_polar (s := ⟨c, r⟩) hp hq).2 ((hA q).1 h))⟩
theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; exact fun E _ _ y z s h t ht _ => ⟨by rw [← h]; exact dist_eq_norm _ _, ht⟩, by
  unfold claim14; intro E _ _ c r p hp v _ q hq; subst hq
  rw [← dist_eq_norm] at hp ⊢
  exact (EuclideanGeometry.Sphere.secondInter_mem (s := ⟨c, r⟩) v).2 hp⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; exact fun V _ _ P _ _ z s t ht a ha _ => ⟨ha, ht⟩, by
  unfold claim15; intro V _ _ P _ _ c r v _ p hp q hq; subst hq
  exact (EuclideanGeometry.Sphere.secondInter_mem (s := ⟨c, r⟩) v).2 hp⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ c p r hr
  rw [EuclideanGeometry.Sphere.power, sub_eq_zero]; exact pow_left_inj₀ dist_nonneg hr two_ne_zero⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro E _ _ c r d t p h; rw [← dist_eq_norm]; exact h.isExtTangent.dist_center⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; exact fun V _ _ P _ _ c r q t p h => h.mem_left⟩

end GapUnblockJB3.Proofs
