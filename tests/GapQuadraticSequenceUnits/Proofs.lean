import GapQuadraticSequenceUnits.Article

namespace GapQuadraticSequenceUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro m
  exact LucasLehmer.X.ω_mul_ωb⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro m
  exact LucasLehmer.X.α_sq⟩

end GapQuadraticSequenceUnits.Proofs
