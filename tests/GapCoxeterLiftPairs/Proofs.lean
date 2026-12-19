import GapCoxeterLiftPairs.Article

namespace GapCoxeterLiftPairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ X x
  exact x.1.toCoxeterSystem.lift_apply_simple x.2.1.property x.2.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ X x
  let s := x.1.toCoxeterSystem
  exact congrArg (s.lift x.2.1) (s.wordProd_braidWord_eq x.2.2.1 x.2.2.2)⟩

end GapCoxeterLiftPairs.Proofs
