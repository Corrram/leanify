import GapCosetActionAgreement.Article

namespace GapCosetActionAgreement.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ H _ x
  exact GrpCat.SurjectiveOfEpiAuxs.agree x⟩

end GapCosetActionAgreement.Proofs
