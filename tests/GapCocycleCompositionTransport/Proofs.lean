import GapCocycleCompositionTransport.Article

namespace GapCocycleCompositionTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  let y := x.2.2.2.2
  exact congrArg (fun z => (⟨x.1,x.2.2.1,x.2.2.2.1,z⟩ : Leanify.Types.ShiftTargetComplexArrow C)) (CochainComplex.HomComplex.Cocycle.equivHomShift_symm_precomp y.2 y.1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  let y := x.2.2.2.2
  exact congrArg (fun z => (⟨x.1,x.2.2.1,x.2.2.2.1,z⟩ : Leanify.Types.ShiftTargetComplexArrow C)) (CochainComplex.HomComplex.Cocycle.equivHomShift_symm_postcomp y.1 y.2)⟩

end GapCocycleCompositionTransport.Proofs
