import GapCoproductFamilySums.Article

namespace GapCoproductFamilySums.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,J,X,a,d,e,h,k,l⟩
  exact IsColimit.desc_self _⟩

end GapCoproductFamilySums.Proofs
