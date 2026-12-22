import GapModulePresentationCovers.Article

namespace GapModulePresentationCovers.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,M,⟨b⟩,P⟩
  exact P.quasicoherentData.coversTop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,M,I,X,⟨h⟩,q⟩
  exact (SheafOfModules.QuasicoherentData.bind M X h q).coversTop⟩

end GapModulePresentationCovers.Proofs
