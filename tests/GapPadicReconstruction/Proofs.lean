import GapPadicReconstruction.Article

namespace GapPadicReconstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p, ⟨h⟩, x⟩
  exact congrArg (fun f : PadicInt p →+* ZMod p => (⟨p, f x⟩ : PadicResidueValue)) PadicInt.toZMod_eq_residueField_comp_residue⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p, ⟨h⟩, x⟩
  exact congrArg (fun z => (⟨p, ⟨h⟩, z⟩ : PadicReconstructionInput)) (PadicInt.lift_self x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p, ⟨h⟩, x, n⟩
  rfl⟩

end GapPadicReconstruction.Proofs
