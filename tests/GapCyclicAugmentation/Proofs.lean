import GapCyclicAugmentation.Article

namespace GapCyclicAugmentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, t, g⟩
  exact ((Rep.FiniteCyclicGroup.resolution.π R g).comm 1 0).symm.trans (by simp; exact CategoryTheory.Limits.zero_comp)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, t, g, V⟩
  exact ((Rep.FiniteCyclicGroup.chainComplexFunctor R g).obj V).d_comp_d 2 1 0⟩

end GapCyclicAugmentation.Proofs
