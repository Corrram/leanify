import GapLocalConstantAdjunctions.Article

namespace GapLocalConstantAdjunctions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact CompHausLike.LocallyConstant.adjunction_left_triangle.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨S,Y,f⟩
  exact Equiv.symm_apply_apply _ _⟩

end GapLocalConstantAdjunctions.Proofs
