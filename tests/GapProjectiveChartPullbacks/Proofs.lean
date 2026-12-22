import GapProjectiveChartPullbacks.Article

namespace GapProjectiveChartPullbacks.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,S,B,k,f,h,U,s⟩
  let := g
  let := k
  let V : TopologicalSpace.Opens (ProjectiveSpectrum B) := ⟨(ProjectiveSpectrum.comap f h.down) ⁻¹' U.carrier, U.isOpen.preimage (ProjectiveSpectrum.comap f h.down).continuous⟩
  exact Proj.isLocallyFraction_comapStructureSheafFun f h.down U V (by exact fun _ h => h) s.val s.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,I,f,n,d,k,h,x⟩
  let := g
  exact (Proj.affineOpenCoverOfIrrelevantLESpan A f d.down k.down h.down).covers x⟩

end GapProjectiveChartPullbacks.Proofs
