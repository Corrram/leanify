import GapScaledHomotopyComponents.Article

namespace GapScaledHomotopyComponents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,f,g,h,n,r⟩
  exact (h.smul r).zero n n (by simp)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,f,g,h,n⟩
  exact h.unop.zero n n (by simp)⟩

end GapScaledHomotopyComponents.Proofs
