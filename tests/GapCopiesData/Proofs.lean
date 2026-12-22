import GapCopiesData.Article

namespace GapCopiesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ x _ rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ x _ rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ x _ rfl
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X _ x _ rfl
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X _ x _ rfl
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro X f _ _ _ ⟨rfl, rfl, rfl⟩
  rfl⟩

end GapCopiesData.Proofs
