import GapRationalRepresentationSums.Article

namespace GapRationalRepresentationSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,f,⟨h⟩,x,y⟩
  exact map_add (AlgebraicIndependent.reprField h) x y⟩

end GapRationalRepresentationSums.Proofs
