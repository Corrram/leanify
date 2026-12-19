import GapHahnCoefficientSections.Article

namespace GapHahnCoefficientSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,r⟩
  exact HahnSeries.coeff_single_same a r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,r⟩
  exact HahnSeries.coeff_single_same a r⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,a⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨f,a⟩
  exact ⟨rfl,HahnSeries.coeff_truncLT_of_le le_rfl f⟩⟩

end GapHahnCoefficientSections.Proofs
