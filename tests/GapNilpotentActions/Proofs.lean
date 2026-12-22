import GapNilpotentActions.Article

namespace GapNilpotentActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ x h
  let d := x.val
  let _ := d.2.val
  let _ := d.2.property
  let _ := x.property
  let _ : LieModule.IsNilpotent L d.1 := h
  exact LieModule.posFittingComp_eq_bot_of_isNilpotent R L d.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ x y h
  let d := x.val
  let _ := d.2.val
  let _ := d.2.property
  let _ := x.property
  let _ : LieModule.IsNilpotent L d.1 := h
  exact LieModule.posFittingCompOf_eq_bot_of_isNilpotent R d.1 y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ x
  let d := x.val
  let _ := d.2.val
  let _ := d.2.property
  let _ := x.property
  change ∀ v : d.1, v ∈ LieModule.weightSpace d.1 (0 : L → R) → ∀ y : L, ⁅y,v⁆ = 0
  intro v hv y
  simpa using (LieModule.mem_weightSpace (M := d.1) (0 : L → R) v).mp hv y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ L _ _ x y h
  let d := x.val
  let _ := d.2.val
  let _ := d.2.property
  let _ := x.property
  let _ : LieModule.IsNilpotent L d.1 := h
  apply top_unique
  rw [← LieModule.zero_genWeightSpace_eq_top_of_nilpotent' (R := R) (L := L) (M := d.1)]
  exact LieModule.genWeightSpace_le_genWeightSpaceOf d.1 y 0⟩

end GapNilpotentActions.Proofs
