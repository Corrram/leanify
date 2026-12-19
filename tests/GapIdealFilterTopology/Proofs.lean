import GapIdealFilterTopology.Article

namespace GapIdealFilterTopology.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro F
  exact IdealFilter.isGabriel_iff F⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F,I⟩
  intro h
  exact WithIdealFilter.mem_nhds_zero_iff.mpr ⟨I,h,Set.Subset.rfl⟩⟩

end GapIdealFilterTopology.Proofs
