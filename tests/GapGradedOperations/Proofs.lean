import GapGradedOperations.Article

namespace GapGradedOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I J s
  exact Quotient.exists_rep s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ d x
  let _ := Classical.typeDecidableEq d.1
  exact d.2.2.left_inv x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro I _ x
  let _ := x.add
  let _ := x.graded
  intro i j a b c
  exact x.graded.mul_add a b c⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro I _ x
  let _ := x.add
  let _ := x.graded
  intro i j a b c
  exact x.graded.mul_add a b c⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro I _ x
  let _ := x.add
  let _ := x.graded
  intro i j a b c
  exact x.graded.mul_add a b c⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro I _ x
  let _ := x.add
  let _ := x.graded
  intro i j a b c
  exact x.graded.mul_add a b c⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro I _ x
  let _ := x.add
  let _ := x.graded
  intro i j a b c
  exact x.graded.mul_add a b c⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro I _ x
  let _ := x.shift
  let _ := x.addA
  let _ := x.addM
  let _ := x.mul
  let _ := x.act
  intro i j a
  exact x.act.smul_zero a⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro I _ x
  let _ := x.shift
  let _ := x.addA
  let _ := x.addM
  let _ := x.mul
  let _ := x.act
  intro i j a
  exact x.act.smul_zero a⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro R _ x
  let _ := x.idx
  let _ := x.add
  let _ := x.scal
  let _ := x.mul
  let _ := x.alg
  exact x.alg.commutes⟩

end GapGradedOperations.Proofs
