import GapCochainHomotopyShifts.Article

namespace GapCochainHomotopyShifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,f,g,h,d,n⟩
  exact (h.shift d).comm n⟩

end GapCochainHomotopyShifts.Proofs
