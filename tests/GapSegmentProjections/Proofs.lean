import GapSegmentProjections.Article

namespace GapSegmentProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ f S y h
  rcases h with ⟨rfl,rfl⟩
  exact fun h => lt_irrefl _ ((f.mem_range_iff_rel' _).mp h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ f h
  exact lt_irrefl _ ((f.mem_range_iff_rel' _).mp (h f.top))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro n _ c h
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro n _ p h
  change ((List.ofFn p.2.partSize).length : ℝ) = (p.2.length : ℝ)
  rw [List.length_ofFn]⟩

end GapSegmentProjections.Proofs
