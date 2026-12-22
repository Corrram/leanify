import GapAlgebraObjectElements.Article

namespace GapAlgebraObjectElements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X x _ r h
  exact (congrArg (fun y : x.1 => r • y) h).trans (smul_zero r)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X r h
  exact (congrArg (algebraMap R X) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X x _ h
  exact (congrArg (Coalgebra.counit (R := R) (A := x.1)) h).trans (map_zero _)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X x _ h
  exact (congrArg (HopfAlgebra.antipode R (A := x.1)) h).trans (map_zero _)⟩

end GapAlgebraObjectElements.Proofs
