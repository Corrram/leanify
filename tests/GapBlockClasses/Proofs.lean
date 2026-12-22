import GapBlockClasses.Article

namespace GapBlockClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact congrArg (Sigma.mk x.1) Quandle.fix⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ X _ _ d x y h
  exact (ModuleCon.toAddCon d).toSetoid.symm h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ X _ d x y h
  exact (SMulCon.toSetoid d).symm h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ X _ d x y h
  exact (VAddCon.toSetoid d).symm h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X u h
  change u.tail = [] at h
  simp [h]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X u h
  change u.tail = [] at h
  simp [h]⟩

end GapBlockClasses.Proofs
