import GapAlgebraData.Article

/-! # Representatives of quotient classes and generators of power bases -/

namespace GapAlgebraData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ r _ u hu x y hx
  rw [← hx, eq_comm]
  exact (u.1.eq).trans (hu x y)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ r _ u hu x y hx
  rw [← hx, eq_comm]
  exact (u.1.eq).trans (hu x y)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ r _ u hu x y hx
  rw [← hx, eq_comm]
  exact (u.1.eq).trans (hu x y)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X r u hr x y ⟨h, hx⟩
  change u.1 = r at hr
  subst r
  exact (Quot.sound h).symm.trans hx⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X _ r u hr x y ⟨h, hx⟩
  change u.1 = r at hr
  subst r
  exact (RingQuot.mkRingHom_rel h).symm.trans hx⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ A _ _ p
  exact p.isIntegral_gen⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro K _ L _ _ p
  exact Nat.cast_pos.mpr p.dim_pos⟩

end GapAlgebraData.Proofs
