import GapGeometricEtalePoints.Article

namespace GapGeometricEtalePoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,h,S,s,X⟩
  let := k
  have := h.down
  exact Scheme.pointSmallEtaleFiberObjToPreimage_surjective s rfl X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,h,S,T,f,s⟩
  rfl⟩

end GapGeometricEtalePoints.Proofs
