import GapLieSubmoduleSeries.Article

namespace GapLieSubmoduleSeries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ M N _ v _
  let _ := v.1.1.2.val
  let _ := v.1.1.2.property
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ M N _ v _
  let _ := v.1.1.2.val
  let _ := v.1.1.2.property
  intro h
  exact (LieSubmodule.Quotient.mk_eq_zero v.1.2).mpr h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ M N _
  let _ := N.1.2.val
  let _ := N.1.2.property
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ L _ _ M N _
  let _ := N.1.2.val
  let _ := N.1.2.property
  exact N.2.idealizer.zero_mem⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ L _ _ M N _
  let _ := N.1.2.val
  let _ := N.1.2.property
  intro h
  apply eq_bot_iff.mpr
  change ⁅(⊤ : LieIdeal R L), N.2⁆ ≤ ⊥
  rw [LieSubmodule.top_lie_le_iff_le_normalizer]
  exact fun v hv x => h v hv x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ L _ _ M v _ h
  let _ := v.1.2.val
  let _ := v.1.2.property
  exact eq_bot_iff.mpr (LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr h))⟩

end GapLieSubmoduleSeries.Proofs
