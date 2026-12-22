import GapCanonicalData.Article

/-! # Canonical constructions and substructures -/

namespace GapCanonicalData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ x
  exact Algebra.IsAlgebraic.isAlgebraic x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ p x _
  exact Algebra.IsAlgebraic.isAlgebraic x.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ x y rfl
  let prime : Fact x.1.val.Prime := ⟨x.1.property.1⟩
  let char := x.1.property.2
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (Perfection.frobenius_pthRoot (R := R) (p := x.1.val)) x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ G _ V g h
  exact FDRep.char_mul_comm V h g⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro K _ V _ _ U ⟨W, rfl⟩ x y ⟨hx, hy⟩
  exact W.add_mem hx hy⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro G _ H ⟨N, rfl⟩ g h hh
  exact N.isNormal'.conj_mem h hh g⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro R _ A ⟨B, rfl⟩ x y ⟨hx, hy⟩
  exact B.toSubring.mul_mem hx hy⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro z w rfl
  exact congrArg (fun n : ℤ => (n : ℝ)) (Zsqrtd.norm_conj z.2)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro M _ S _ ⟨I, u⟩ hu ⟨J, v⟩ hv a ⟨hx, hy⟩
  have h : I = J := SetLike.coe_injective (hu.trans hv.symm)
  subst J
  exact congrArg (Sigma.mk I) (hx.symm.trans hy)⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro K _ G _ V W g ⟨e⟩
  exact congrFun (FDRep.char_iso e) g⟩

end GapCanonicalData.Proofs
