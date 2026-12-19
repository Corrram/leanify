import GapRightArrowHomotopyDiagonals.Article

namespace GapRightArrowHomotopyDiagonals.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,U,V,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,U,V,f,g,⟨e⟩⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,U,V,f,g,k⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,a,U,V,f,g,k⟩
  exact ⟨k.symm⟩⟩

end GapRightArrowHomotopyDiagonals.Proofs
