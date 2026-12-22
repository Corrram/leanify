import GapKaroubiResolutionCarriers.Article

namespace GapKaroubiResolutionCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  simp only [CategoryTheory.Abelian.LeftResolution.karoubi.π_app_toKaroubi_obj]
  rfl⟩

end GapKaroubiResolutionCarriers.Proofs
