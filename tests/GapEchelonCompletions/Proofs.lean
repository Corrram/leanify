import GapEchelonCompletions.Article

namespace GapEchelonCompletions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A D _
  let _ := D.1.2.1
  exact D.2.L_lowerTriangular⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A D _
  let _ := D.1.2.1
  exact D.2.L_diag_ne_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ x
  let _ := Classical.decEq (RatFunc X)
  exact neg_neg (x : RatFunc.CompletionAtInfty X)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ _ v _ x _
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ _ _ K _ _ _ P _ _ u _
  rfl⟩

end GapEchelonCompletions.Proofs
