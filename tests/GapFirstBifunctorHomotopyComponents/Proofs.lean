import GapFirstBifunctorHomotopyComponents.Article

namespace GapFirstBifunctorHomotopyComponents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,f,g,h,⟨t⟩,n⟩
  exact (mapBifunctorMapHomotopy₁ h (𝟙 L) F (.up ℤ)).zero n n (by simp)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,f,g,h,⟨t⟩,n⟩
  exact (mapBifunctorMapHomotopy₁ h (𝟙 L) F (.up ℤ)).zero n n (by simp)⟩

end GapFirstBifunctorHomotopyComponents.Proofs
