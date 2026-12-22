import GapModuleRealizations.Article

namespace GapModuleRealizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let _ := x.hp
  let _ := x.cp
  let _ := x.perfect
  let _ := x.sourceAdd
  let _ := x.targetAdd
  let _ := x.source
  let _ := x.target
  exact x.f.frob_equivariant⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  let _ := x.hp
  let _ := x.cp
  let _ := x.perfect
  let _ := x.sourceAdd
  let _ := x.targetAdd
  let _ := x.source
  let _ := x.target
  exact x.f.frob_equivariant⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ _ ⟨p,m,x⟩
  let _ : Fact p.val.Prime := ⟨p.property.1⟩
  exact congrArg (fun y => (⟨p,m,y⟩ : StandardCrystalPoint R)) (neg_neg x)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X _ _ x
  exact x.2.2.property⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ X _ _ ⟨f,x⟩
  exact congrArg (Sigma.mk f) (neg_neg x)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ f
  exact LieAlgebra.lieCharacter_apply_lie f⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro R _ F _ ⟨f,x⟩ _
  exact congrArg (Sigma.mk f) (neg_neg x)⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ ⟨m,x⟩
  exact congrArg (Sigma.mk m) (neg_neg x)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro R _ ⟨m,x⟩
  exact congrArg (Sigma.mk m) (neg_neg x)⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro R _ ⟨m,x⟩
  exact congrArg (Sigma.mk m) (neg_neg x)⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  rintro K _ ⟨f,n,x⟩
  exact congrArg (fun y => (⟨f,n,y⟩ : SplittingStagePoint K)) (neg_neg x)⟩

end GapModuleRealizations.Proofs
