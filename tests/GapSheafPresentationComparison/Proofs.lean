import GapSheafPresentationComparison.Article

namespace GapSheafPresentationComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let _ := D.a
  let _ := D.b
  let _ := D.p
  exact congrArg (fun y => (⟨D,y⟩ : TransportedRelationMap X)) (D.H.mapRelations_mapGenerators D.F D.u)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ D
  let _ := D.a
  let _ := D.b
  let _ := D.p
  exact congrArg (fun y => (⟨D,y⟩ : TransportedGeneratorMap X)) (D.H.map_π_eq D.F D.u)⟩

end GapSheafPresentationComparison.Proofs
