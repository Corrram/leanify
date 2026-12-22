import GapLinearizedPoint.Article

namespace GapLinearizedPoint.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ x
  exact congrArg (fun f => f.toLinearMap x) (Representation.LinearizeMonoidal.η_ε R G)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ x h
  change x = 0 at h
  subst x
  exact map_zero (Representation.LinearizeMonoidal.ε R G)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ G _ x
  exact congrArg (fun f => f.toLinearMap x) (Representation.LinearizeMonoidal.ε_η R G)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ G _ x h
  change x = 0 at h
  subst x
  exact map_zero (Representation.LinearizeMonoidal.η R G)⟩

end GapLinearizedPoint.Proofs
