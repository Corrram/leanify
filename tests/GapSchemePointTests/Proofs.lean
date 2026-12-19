import GapSchemePointTests.Article

namespace GapSchemePointTests.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U⟩
  intro h
  exact Scheme.IsGermInjective.of_openCover U⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,S,P,f,g,x,y⟩
  intro h hf e
  exact Scheme.IsJointlySurjectivePreserving.exists_preimage_snd_triplet_of_prop hf x y e⟩

end GapSchemePointTests.Proofs
