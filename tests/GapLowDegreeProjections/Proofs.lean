import GapLowDegreeProjections.Article

namespace GapLowDegreeProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact (ModuleCat.epi_iff_surjective (groupHomology.H0π x.2.2)).mp inferInstance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact (ModuleCat.epi_iff_surjective (groupHomology.H1π x.2.2)).mp inferInstance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact (ModuleCat.epi_iff_surjective (groupHomology.H2π x.2.2)).mp inferInstance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact (ModuleCat.epi_iff_surjective (groupCohomology.H1π x.2.2)).mp inferInstance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro x
  exact (ModuleCat.epi_iff_surjective (groupCohomology.H2π x.2.2)).mp inferInstance⟩

end GapLowDegreeProjections.Proofs
