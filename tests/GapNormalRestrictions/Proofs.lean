import GapNormalRestrictions.Article

namespace GapNormalRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ d u _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ d u _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ d u _
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ L _ _ d u _ h
  let _ := u.1.property
  change u.2.restrictNormal u.1.val = 1
  exact (AlgEquiv.restrictNormal_eq_one_iff u.1.val u.2).mpr fun x hx => h ⟨x,hx⟩⟩

end GapNormalRestrictions.Proofs
