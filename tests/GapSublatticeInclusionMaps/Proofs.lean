import GapSublatticeInclusionMaps.Article

namespace GapSublatticeInclusionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, P⟩
  intro b t s i x
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end GapSublatticeInclusionMaps.Proofs
