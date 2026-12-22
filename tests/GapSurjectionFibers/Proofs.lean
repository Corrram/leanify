import GapSurjectionFibers.Article

namespace GapSurjectionFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ H _ d x _
  exact congrArg (Sigma.mk x.1) ((MonoidHom.fiberEquivOfSurjective x.1.1.property x.1.2.1 x.1.2.2).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ H _ d x _
  exact congrArg (Sigma.mk x.1) ((MonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.2).apply_symm_apply ((MonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.1) x.2))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ H _ d x _ h
  exact ((MonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.2).apply_symm_apply ((MonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.1) x.2)).trans h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ H _ d x _
  exact congrArg (Sigma.mk x.1) ((AddMonoidHom.fiberEquivOfSurjective x.1.1.property x.1.2.1 x.1.2.2).symm_apply_apply x.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ H _ d x _
  exact congrArg (Sigma.mk x.1) ((AddMonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.2).apply_symm_apply ((AddMonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.1) x.2))⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ H _ d x _ h
  exact ((AddMonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.2).apply_symm_apply ((AddMonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.1) x.2)).trans h⟩

end GapSurjectionFibers.Proofs
