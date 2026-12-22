import GapActionsOnSummands.Article

namespace GapActionsOnSummands.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,h,i,a,b⟩
  exact Sum.Lex.sep _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f,g⟩
  intro a b
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,C,D,f,g⟩
  intro z
  cases z <;> rfl⟩

end GapActionsOnSummands.Proofs
