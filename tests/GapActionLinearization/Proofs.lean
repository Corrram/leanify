import GapActionLinearization.Article

namespace GapActionLinearization.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ x v _ g h
  exact (congrArg (Representation.linearize R G v.1 g) h).trans (map_zero _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ x y f _ v _ h
  exact (congrArg (Representation.linearizeMap (k := R) v.1.2.2) h).trans (map_zero _)⟩

end GapActionLinearization.Proofs
