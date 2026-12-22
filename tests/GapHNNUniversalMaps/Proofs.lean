import GapHNNUniversalMaps.Article

namespace GapHNNUniversalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d x _
  exact congrArg (fun y => (⟨x.1,y⟩ : HnnElement G)) (HNNExtension.equiv_eq_conj (φ := x.1.iso) x.2).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d x _
  exact HNNExtension.lift_t (φ := x.1.iso) x.2.1 x.2.2.val x.2.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d x _
  funext g
  exact HNNExtension.lift_of (φ := x.1.iso) x.2.1 x.2.2.val x.2.2.property g⟩

end GapHNNUniversalMaps.Proofs
