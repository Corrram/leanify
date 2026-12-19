import GapFiberwiseCoconeTransfers.Article

namespace GapFiberwiseCoconeTransfers.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,a,h⟩
  exact IsColimit.desc_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,a,h⟩
  exact IsColimit.desc_self _⟩

end GapFiberwiseCoconeTransfers.Proofs
