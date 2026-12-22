import GapWittOperations.Article

namespace GapWittOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩
  exact WittVector.nsmul_coeff x.2 x.1.2.2 x.1.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩
  dsimp only
  rw [nsmul_eq_mul, mul_comm]
  exact WittVector.mulN_coeff x.2 x.1.2.2 x.1.2.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩
  exact WittVector.zsmul_coeff x.2 x.1.2.2 x.1.2.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩
  exact WittVector.pow_coeff x.2 x.1.2.2 x.1.2.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ x
  let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩
  intro h
  dsimp only
  rw [h,pow_zero]⟩

end GapWittOperations.Proofs
