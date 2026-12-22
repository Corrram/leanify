import GapComplementaryDifferentials.Article

namespace GapComplementaryDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,J,⟨j⟩,P,K,f,⟨h⟩,⟨k⟩,x⟩
  exact ((P.basisKaehlerOfIsCompl h k).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,u,⟨h⟩,x⟩
  exact ((Algebra.Generators.basisCotangentAway S u).repr).symm_apply_apply x⟩

end GapComplementaryDifferentials.Proofs
