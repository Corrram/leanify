import GapInjectiveConeProjections.Article

namespace GapInjectiveConeProjections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨e⟩,K,L⟩
  exact (CochainComplex.cm5b.homotopyEquiv K L).quasiIso_hom⟩

end GapInjectiveConeProjections.Proofs
