import GapAdjointRootStrings.Article

namespace GapAdjointRootStrings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ L _ _ x
  let _ := x.fd
  let _ := x.kl
  let _ := x.cartan
  let _ := x.tri
  exact LieAlgebra.IsKilling.coe_coroot_mem_corootSubmodule x.α⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ _ L _ _ x
  let _ := x.fd
  let _ := x.kl
  let _ := x.cartan
  let _ := x.tri
  exact LieAlgebra.IsKilling.apply_coroot_eq_cast' x.α x.β⟩

end GapAdjointRootStrings.Proofs
