import GapTerminalObjectDuality.Article

namespace GapTerminalObjectDuality.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,x⟩
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,x⟩
  exact Subsingleton.elim _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,u,Y⟩
  exact (u Y).uniq _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,f,⟨h⟩,Y⟩
  exact h Y _⟩

end GapTerminalObjectDuality.Proofs
