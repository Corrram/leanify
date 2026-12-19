import GapGeometricFunctorIdentities.Article

namespace GapGeometricFunctorIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, k, A⟩
  exact (Module.Grassmannian.functor (R := R) (M := M) k).map_id A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R
  exact CommRing.Pic.functor.map_id R⟩

end GapGeometricFunctorIdentities.Proofs
