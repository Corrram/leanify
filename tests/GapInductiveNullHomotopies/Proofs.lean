import GapInductiveNullHomotopies.Article

namespace GapInductiveNullHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,P,Q,e,z,o,⟨h⟩,⟨w⟩,s,n⟩
  exact (Homotopy.mkCoinductive e z h o w s).comm n⟩

end GapInductiveNullHomotopies.Proofs
