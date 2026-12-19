import GapLeftInducedHomologySquares.Article

namespace GapLeftInducedHomologySquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,T,h,k,f⟩
  exact (ShortComplex.leftHomologyMapData f h k).commπ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,T,h,k,u,v⟩
  rfl⟩

end GapLeftInducedHomologySquares.Proofs
