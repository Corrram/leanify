import GapCenterUnitMaps.Article

namespace GapCenterUnitMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x h
  exact unitsCenterToCenterUnits_injective M (h.trans (map_one (unitsCenterToCenterUnits M)).symm)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x h
  have he : x.2.val * (x.1.fromCommLeftInv x.2).val = 1 := x.2.property.choose_spec
  change x.2.val = 1 at h
  simpa only [h, one_mul] using he⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ x h
  exact addUnitsCenterToCenterAddUnits_injective M (h.trans (map_zero (addUnitsCenterToCenterAddUnits M)).symm)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ x h
  have he : x.2.val + (x.1.fromCommLeftNeg x.2).val = 0 := x.2.property.choose_spec
  change x.2.val = 0 at h
  simpa only [h, zero_add] using he⟩

end GapCenterUnitMaps.Proofs
