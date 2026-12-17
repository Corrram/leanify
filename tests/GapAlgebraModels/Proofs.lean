import GapAlgebraModels.Article

namespace GapAlgebraModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ I J _
  exact J.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ i
  exact i.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ A _ _ p ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ A _ _ p ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ p ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ H _ T _
  obtain ⟨y, _, _⟩ := T.2.property.existsUnique (0 : G)
  exact ⟨y.1.1, y.1.2⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ _ _ x
  rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two, pow_two]⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ X _ _ ⟨i,s,x⟩
  exact congrArg (fun y => (⟨i,s,y⟩ : PolynomialTensorLift R X)) (neg_neg x)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro R _ ⟨i,a,x⟩
  let _ := Classical.typeDecidableEq i
  exact congrArg (fun y => (⟨i,a,y⟩ : FreeProductPowerPoint R)) (add_assoc (x+x) x x).symm⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro R _ s
  let _ := s.idx
  let _ := s.decI
  let _ := s.graded
  exact ⟨0,s.sub.toSubsemiring.zero_mem⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ X _ _ s
  let _ := s.idx
  let _ := s.decI
  let _ := s.graded
  let _ := s.decJ
  let _ := s.decomp
  let _ := s.act
  let _ := s.compat
  exact ⟨0,s.sub.toSubmodule.zero_mem⟩⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro R _ G _ x
  let _ := x.1.property
  exact x.2.ne_zero⟩

end GapAlgebraModels.Proofs
