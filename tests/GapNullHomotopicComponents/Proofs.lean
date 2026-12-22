import GapNullHomotopicComponents.Article

namespace GapNullHomotopicComponents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,t,⟨w⟩,n⟩
  exact (Homotopy.nullHomotopy (C := K) (D := L) t w).comm n⟩

end GapNullHomotopicComponents.Proofs
