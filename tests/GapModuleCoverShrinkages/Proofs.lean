import GapModuleCoverShrinkages.Article

namespace GapModuleCoverShrinkages.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,M,q⟩
  exact q.shrink.coversTop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,M,q⟩
  exact q.shrink.coversTop⟩

end GapModuleCoverShrinkages.Proofs
