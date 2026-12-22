import GapFiniteMeasureData.Article

namespace GapFiniteMeasureData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  simp [MeasureTheory.ProbabilityMeasure.mass_toFiniteMeasure]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro m
  exact m.mass.property⟩

end GapFiniteMeasureData.Proofs
