import GapOrderedFunctorActions.Article

namespace GapOrderedFunctorActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact preordToCat.{0}.map_id X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact PartOrd.uliftFunctor.{0,0}.map_id X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X
  exact typeToBoolAlgOp.{0}.map_id X⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X
  exact fintypeToFinBoolAlgOp.{0}.map_id X⟩

end GapOrderedFunctorActions.Proofs
