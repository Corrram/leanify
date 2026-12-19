import GapAmalgamUniversalMaps.Article

namespace GapAmalgamUniversalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d x _
  let _ := x.1.groups
  exact congrArg (fun y => (⟨x.1,y⟩ : AmalgamElement G)) (Monoid.PushoutI.of_apply_eq_base x.1.maps x.2.1 x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d x _
  let _ := x.1.groups
  exact congrArg (fun y => (⟨x.1,y⟩ : AmalgamElement G)) (Monoid.PushoutI.ofCoprodI_of (φ := x.1.maps) x.2.1 (x.1.maps x.2.1 x.2.2))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d x _
  let _ := x.1.groups
  funext g
  exact Monoid.PushoutI.lift_base (φ := x.1.maps) x.2.val.1 x.2.val.2 x.2.property g⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ d x _
  rfl⟩

end GapAmalgamUniversalMaps.Proofs
