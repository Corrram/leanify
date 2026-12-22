import GapHahnFamilyOperations.Article

namespace GapHahnFamilyOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,g⟩
  exact HahnSeries.SummableFamily.hsum_mul f g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,e⟩
  exact HahnSeries.SummableFamily.hsum_equiv e f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,e⟩
  exact HahnSeries.SummableFamily.hsum_embDomain f e⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨f,w,i⟩
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨f,i⟩
  rfl⟩

end GapHahnFamilyOperations.Proofs
