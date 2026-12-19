import GapBaseChangeElements.Article

namespace GapBaseChangeElements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, B, a, b, C, y, x⟩
  apply Subalgebra.tmul_mem_baseChange
  exact x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, B, a, b, f, M⟩
  exact (Submodule.mapAlgEquiv f).symm_apply_apply M⟩

end GapBaseChangeElements.Proofs
