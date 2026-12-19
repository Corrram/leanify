import GapFormalCechSplittings.Article

namespace GapFormalCechSplittings.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,U,T,i,⟨h⟩,k,d,n⟩
  exact (U.extraDegeneracyCech k d).s_comp_δ₀ n⟩

end GapFormalCechSplittings.Proofs
