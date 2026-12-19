import GapIntertwiningTensors.Article

namespace GapIntertwiningTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ d x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ d x _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ R _ d x _ h
  exact (congrArg (Representation.IntertwiningMap.tensor x.1.1.2.2.hom' x.1.2.2.2.hom') h).trans (map_zero _)⟩

end GapIntertwiningTensors.Proofs
