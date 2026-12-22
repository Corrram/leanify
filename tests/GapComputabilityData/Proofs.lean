import GapComputabilityData.Article

namespace GapComputabilityData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro _ _ f g rfl rfl h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro _ rfl
  exact ⟨Turing.idComputableInPolyTime (id : List Bool → List Bool)⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro f ⟨m⟩
  exact ⟨m.toTM2ComputableInTime⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro f ⟨m⟩
  exact ⟨m.toTM2Computable⟩⟩

end GapComputabilityData.Proofs
