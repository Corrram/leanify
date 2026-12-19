import GapIdentityComplexHomotopies.Article

namespace GapIdentityComplexHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,f,g,h,n⟩
  change h.hom n (n-1) + 0 = _
  exact add_zero _⟩

end GapIdentityComplexHomotopies.Proofs
