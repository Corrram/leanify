import GapTransfiniteSegments.Article

namespace GapTransfiniteSegments.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,J,o,b,s,⟨w⟩,d,j⟩
  exact (d.iic j).fac⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,J,o,b,s,⟨w⟩,d,j⟩
  exact (d.ici j).fac⟩

end GapTransfiniteSegments.Proofs
