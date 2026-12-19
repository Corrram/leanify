import GapListExtractions.Article

namespace GapListExtractions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,d,⟨x,h⟩,l⟩
  dsimp only
  rw [List.extractp]
  simp [h]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,l⟩
  exact List.kextract_eq_dlookup_kerase k l⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro x
  exact ⟨rfl,rfl⟩⟩

end GapListExtractions.Proofs
