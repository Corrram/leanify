import GapBoundedMapIdentities.Article

namespace GapBoundedMapIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact ⟨TopHom.comp_id f, fun g h => TopHom.copy_eq f g h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact ⟨BotHom.comp_id f, fun g h => BotHom.copy_eq f g h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact ⟨BoundedOrderHom.comp_id f, fun g h => BoundedOrderHom.copy_eq f g h⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L, l, f⟩
  exact ⟨sInfHom.comp_id f, fun g h => sInfHom.copy_eq f g h⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨L, l, f⟩
  exact ⟨sSupHom.comp_id f, fun g h => sSupHom.copy_eq f g h⟩⟩

end GapBoundedMapIdentities.Proofs
