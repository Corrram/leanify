import GapLatticeMapIdentities.Article

namespace GapLatticeMapIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact ⟨SupBotHom.comp_id f, fun g h => SupBotHom.copy_eq f g h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact ⟨BoundedLatticeHom.comp_id f, fun g h => BoundedLatticeHom.copy_eq f g h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact ⟨FrameHom.comp_id f, fun g h => FrameHom.copy_eq f g h⟩⟩

end GapLatticeMapIdentities.Proofs
