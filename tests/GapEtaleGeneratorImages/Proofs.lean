import GapEtaleGeneratorImages.Article

namespace GapEtaleGeneratorImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨P,x⟩
  exact fun h => h.isUnit_derivative_f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨P,x,h⟩
  exact P.lift_X x h⟩

end GapEtaleGeneratorImages.Proofs
