import GapInducedTruncationOrthogonality.Article

namespace GapInducedTruncationOrthogonality.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,P,⟨q⟩,⟨h⟩,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact (P.tStructure t).zero' f x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact (t.onPlus).zero' f x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact (t.onMinus).zero' f x y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact (t.onBounded).zero' f x y⟩

end GapInducedTruncationOrthogonality.Proofs
