import GapLiftedGroupCycles.Article

namespace GapLiftedGroupCycles.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,n,f,⟨h⟩⟩
  exact groupHomology.iCycles_mk (A := A) (n := n) (by simp) f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,X,⟨s⟩,i,y,x,⟨h⟩⟩
  exact groupHomology.iCycles_mk (A := X.X₁) rfl x _⟩

end GapLiftedGroupCycles.Proofs
