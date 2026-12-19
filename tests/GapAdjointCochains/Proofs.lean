import GapAdjointCochains.Article

namespace GapAdjointCochains.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ x
  exact DFunLike.congr_fun (LieModule.Cohomology.d₂₃_comp_d₁₂ R L L) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ x
  let _ := x.grade
  let _ := x.decomp
  let _ := x.compat
  exact SetLike.GradedBracket.bracket_mem x.u.property x.v.property⟩

end GapAdjointCochains.Proofs
