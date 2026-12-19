import GapPreimageCochainHomotopies.Article

namespace GapPreimageCochainHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,f,g,F,⟨q⟩,⟨u⟩,⟨v⟩,h,n⟩
  exact (F.preimageHomotopy (f₁ := f) (f₂ := g) h).comm n⟩

end GapPreimageCochainHomotopies.Proofs
