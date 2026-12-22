import GapPullbackImagesData.Article

namespace GapPullbackImagesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X p _
  exact congrArg (fun s : p.1 => (⟨p.1,s⟩ : VASchemePointsOf)) p.2.2.2.2.2.hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X p _
  exact congrArg (fun s : p.1 => (⟨p.1,s⟩ : VASchemePointsOf)) p.2.2.2.2.2.hy⟩

end GapPullbackImagesData.Proofs
