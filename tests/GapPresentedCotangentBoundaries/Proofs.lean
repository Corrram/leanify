import GapPresentedCotangentBoundaries.Article

namespace GapPresentedCotangentBoundaries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,I,Q,x,y⟩
  exact map_add (Algebra.Generators.H1Cotangent.δAux R Q) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,I,Q,J,P,x,y⟩
  exact map_add (Algebra.Generators.H1Cotangent.δ Q P) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,I,Q,J,P,x⟩
  exact (Algebra.Generators.CotangentSpace.compEquiv Q P).symm_apply_apply x⟩

end GapPresentedCotangentBoundaries.Proofs
