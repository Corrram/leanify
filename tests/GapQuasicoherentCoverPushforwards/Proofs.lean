import GapQuasicoherentCoverPushforwards.Article

namespace GapQuasicoherentCoverPushforwards.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,F,⟨u⟩,⟨w⟩,⟨a⟩,⟨b⟩,⟨e⟩,φ,η,⟨h⟩,M,P⟩
  exact (SheafOfModules.QuasicoherentData.pushforward F φ η h P).coversTop⟩

end GapQuasicoherentCoverPushforwards.Proofs
