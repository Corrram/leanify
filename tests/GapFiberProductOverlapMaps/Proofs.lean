import GapFiberProductOverlapMaps.Article

namespace GapFiberProductOverlapMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,U,f,g,i,j⟩
  exact Scheme.Pullback.pullbackFstιToV_fst U f g i j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,U,f,g,s,i,j⟩
  exact Scheme.Pullback.gluedLiftPullbackMap_snd U f g s i j⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,Z,U,f,g,s⟩
  rfl⟩

end GapFiberProductOverlapMaps.Proofs
