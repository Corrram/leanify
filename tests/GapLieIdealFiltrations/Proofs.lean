import GapLieIdealFiltrations.Article

namespace GapLieIdealFiltrations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ d x h
  exact LieAlgebra.derivedSeriesOfIdeal_succ_le d.1 d.2 h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ d x h
  change d.2 = 0 at h
  rw [h, LieIdeal.lcs_zero]
  exact LieSubmodule.mem_top _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ I
  exact LieAlgebra.abelian_derivedAbelianOfIdeal I.val⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ L _ _ H
  exact H.toLieSubmodule.zero_mem⟩

end GapLieIdealFiltrations.Proofs
