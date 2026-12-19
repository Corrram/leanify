import GapNaturalInverseLimitMaps.Article

namespace GapNaturalInverseLimitMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,l,X,i⟩
  intro F f e h x
  exact (InverseSystem.invLimEquiv h).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,l,X,i⟩
  intro F f e h b k j x
  exact (InverseSystem.piEquivLim h b k j).symm_apply_apply x⟩

end GapNaturalInverseLimitMaps.Proofs
