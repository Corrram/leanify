import GapFiniteRegularTranslations.Article

namespace GapFiniteRegularTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,t,x,y,f⟩
  exact TannakaDuality.FiniteGroup.rightRegular_apply x y f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,t,x,y,f⟩
  exact TannakaDuality.FiniteGroup.leftRegular_apply x y f⟩

end GapFiniteRegularTranslations.Proofs
