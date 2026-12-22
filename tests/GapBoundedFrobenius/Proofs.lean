import GapBoundedFrobenius.Article

namespace GapBoundedFrobenius.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ d
  let _ := d.property.1
  let _ := d.property.2.choose
  exact map_one (IsPurelyInseparable.iterateFrobenius K L d.val.1 d.property.2.choose_spec)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ d
  let _ := d.property.1
  let _ := d.property.2.choose
  exact map_zero (IsPurelyInseparable.iterateFrobeniusₛₗ K K L d.val.1 d.property.2.choose_spec)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ d
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ A _ _ d
  let _ := d.property
  exact (Subalgebra.perfectClosure R A d.val).one_mem⟩

end GapBoundedFrobenius.Proofs
