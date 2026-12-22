import GapFreeGroupWordCoordinates.Article

namespace GapFreeGroupWordCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ x
  exact (IsFreeGroup.mulEquiv G).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ x
  have eq : FreeGroup.lift (IsFreeGroup.of (G := G)) = (IsFreeGroup.mulEquiv G).toMonoidHom := by ext; simp [IsFreeGroup.of]
  exact DFunLike.congr_fun eq x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ _ x
  exact (IsFreeAddGroup.addEquiv G).apply_symm_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ _ x
  have eq : FreeAddGroup.lift (IsFreeAddGroup.of (G := G)) = (IsFreeAddGroup.addEquiv G).toAddMonoidHom := by ext; simp [IsFreeAddGroup.of]
  exact DFunLike.congr_fun eq x⟩

end GapFreeGroupWordCoordinates.Proofs
