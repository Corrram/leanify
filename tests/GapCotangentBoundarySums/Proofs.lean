import GapCotangentBoundarySums.Article

namespace GapCotangentBoundarySums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x,y⟩
  exact map_add (Algebra.H1Cotangent.δ R S T) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x,y⟩
  exact map_add (KaehlerDifferential.kerCotangentToTensor R S T) x y⟩

end GapCotangentBoundarySums.Proofs
