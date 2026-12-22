import GapHahnExpansionFamilies.Article

namespace GapHahnExpansionFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,h,n⟩
  exact HahnSeries.SummableFamily.powers_of_orderTop_pos h.down n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,h,p,n⟩
  exact HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos h.down p n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,h,r,n⟩
  exact HahnSeries.SummableFamily.binomialFamily_apply h.down r n⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨f,h⟩
  rfl⟩

end GapHahnExpansionFamilies.Proofs
