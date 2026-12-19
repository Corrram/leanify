import GapCollectingModuleBases.Article

namespace GapCollectingModuleBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ d x _
  let _ := Classical.decEq x.1.1
  exact congrFun (x.1.2.1.property.collectedBasis_coe x.1.2.2.2) x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ x h
  exact (congrArg (DirectSum.lid R M Unit) h).trans (map_zero _)⟩

end GapCollectingModuleBases.Proofs
