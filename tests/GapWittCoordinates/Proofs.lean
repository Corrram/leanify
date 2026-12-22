import GapWittCoordinates.Article

namespace GapWittCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact WittVector.add_coeff x.2.2.1 x.2.2.2 x.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact WittVector.sub_coeff x.2.2.1 x.2.2.2 x.2.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact WittVector.mul_coeff x.2.2.1 x.2.2.2 x.2.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact WittVector.neg_coeff x.2.2 x.2.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  simp only [WittVector.peval, WittVector.wittZero_eq_zero, map_zero]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  intro h
  rw [h]
  simp only [WittVector.peval, WittVector.wittOne_zero_eq_one, map_one]⟩

end GapWittCoordinates.Proofs
