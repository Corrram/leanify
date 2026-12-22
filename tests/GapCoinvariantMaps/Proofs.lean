import GapCoinvariantMaps.Article

namespace GapCoinvariantMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ x
  apply congrArg (Sigma.mk x.1)
  apply Representation.Coinvariants.hom_ext
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ G _ x
  let d := x.1
  exact ⟨d, congrArg (fun f => (⟨d,d,f⟩ : ActionCoinvariantMap R G)) (Representation.Coinvariants.map_id d.ρ)⟩⟩

end GapCoinvariantMaps.Proofs
