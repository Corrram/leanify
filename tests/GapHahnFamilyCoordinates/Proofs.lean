import GapHahnFamilyCoordinates.Article

namespace GapHahnFamilyCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,a,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨i,x⟩
  exact HahnSeries.SummableFamily.hsum_single i x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,i⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨f,g⟩
  exact map_add (HahnSeries.SummableFamily.lsum (Γ := ℤ) (R := ℚ) (α := ℕ)) f g⟩

end GapHahnFamilyCoordinates.Proofs
