import GapRightInducedHomologySquares.Article

namespace GapRightInducedHomologySquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,T,h,k,f⟩
  exact (ShortComplex.rightHomologyMapData f h k).commι⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,T,h,k,u,v⟩
  rfl⟩

end GapRightInducedHomologySquares.Proofs
