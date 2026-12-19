import GapRealCompletionChoices.Article

namespace GapRealCompletionChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro s
  exact Real.ringEquivCauchy.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro s
  dsimp only
  intro h
  exact NNReal.gi.choice_eq s h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨M,a,l,x,y⟩
  intro b u z n h
  exact map_add (Archimedean.embedReal M) x y⟩

end GapRealCompletionChoices.Proofs
