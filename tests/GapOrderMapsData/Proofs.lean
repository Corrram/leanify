import GapOrderMapsData.Article

namespace GapOrderMapsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ Y _ _ ⟨g, rfl⟩
  exact map_top g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ F A hA t rfl
  apply (hA _).mpr
  exact F.top_mem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ F A hA t rfl
  apply (hA _).mpr
  exact F.top_mem⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X _ F A hA t rfl
  apply (hA _).mpr
  obtain ⟨y, hy, h⟩ := F.isCofinal ⊤
  rwa [top_le_iff.mp h] at hy⟩

end GapOrderMapsData.Proofs
