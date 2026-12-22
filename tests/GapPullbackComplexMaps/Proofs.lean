import GapPullbackComplexMaps.Article

namespace GapPullbackComplexMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  intro A B Y p q f g h
  exact h.mono_shortComplex'_f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  exact (HomotopyCategory.spectralObjectMappingCone V).ω₁.map_id X⟩

end GapPullbackComplexMaps.Proofs
