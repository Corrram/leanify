import GapCircleLiftTranslations.Article

namespace GapCircleLiftTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨x,y⟩
  exact CircleDeg1Lift.translate_apply x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro s
  exact s.transnumAuxSeq_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,s,t⟩
  exact map_sup (Dynamics.coverEntropySupBotHom f) s t⟩

end GapCircleLiftTranslations.Proofs
