import GapRepresentablePresheafColimits.Article

namespace GapRepresentablePresheafColimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,P⟩
  exact IsColimit.desc_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,P⟩
  exact IsColimit.desc_self _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,P⟩
  exact IsColimit.desc_self _⟩

end GapRepresentablePresheafColimits.Proofs
