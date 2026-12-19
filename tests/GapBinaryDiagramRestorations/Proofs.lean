import GapBinaryDiagramRestorations.Article

namespace GapBinaryDiagramRestorations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,W,X,Y,Z,f,g,h,k,t,x⟩
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,W,X,Y,Z,f,g,h,k,t,x⟩
  exact Subsingleton.elim _ _⟩

end GapBinaryDiagramRestorations.Proofs
