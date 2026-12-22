import GapPresheafFreeAdjuncts.Article

namespace GapPresheafFreeAdjuncts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ f
  rcases f with ⟨R,F,G,f⟩
  exact congrArg (fun z => (⟨R,F,G,z⟩ : FreePresheafAssignment X)) ((PresheafOfModules.freeHomEquiv (R := R) (F := F) (G := G)).apply_symm_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ f
  rw [PresheafOfModules.freeAdjunction_homEquiv]
  rfl⟩

end GapPresheafFreeAdjuncts.Proofs
