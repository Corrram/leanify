import GapDifferentialIdeals.Article

namespace GapDifferentialIdeals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, h, x⟩
  exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, h⟩
  exact KaehlerDifferential.kerTotal_eq R S⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, S, h⟩
  rfl⟩

end GapDifferentialIdeals.Proofs
