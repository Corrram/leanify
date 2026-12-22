import GapHeytingMapsData.Article

namespace GapHeytingMapsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ Y _ _ ⟨g, rfl⟩ x y h
  exact OrderHomClass.mono g h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ Y _ _ ⟨g, rfl⟩ x y h
  exact OrderHomClass.mono g h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ Y _ _ ⟨g, rfl⟩ x y h
  exact OrderHomClass.mono g h⟩

end GapHeytingMapsData.Proofs
