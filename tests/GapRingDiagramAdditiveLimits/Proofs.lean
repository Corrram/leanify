import GapRingDiagramAdditiveLimits.Article

namespace GapRingDiagramAdditiveLimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F⟩
  exact (RingCat.sectionsSubring F).one_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,s,i⟩
  exact (RingCat.forget₂AddCommGroupPreservesLimitsAux F).fac s i⟩

end GapRingDiagramAdditiveLimits.Proofs
