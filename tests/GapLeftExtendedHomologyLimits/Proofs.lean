import GapLeftExtendedHomologyLimits.Article

namespace GapLeftExtendedHomologyLimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,j,h⟩
  exact (HomologicalComplex.extend.leftHomologyData.isColimitCokernelCofork K e (j := j) rfl rfl rfl rfl rfl _ h.hi _ h.hπ).fac _ WalkingParallelPair.one⟩

end GapLeftExtendedHomologyLimits.Proofs
