import GapFormalCoproductCofans.Article

namespace GapFormalCoproductCofans.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,f⟩
  exact IsColimit.desc_self _⟩

end GapFormalCoproductCofans.Proofs
