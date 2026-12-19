import GapHeytingMapIdentities.Article

namespace GapHeytingMapIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact ⟨HeytingHom.comp_id f, fun g h => HeytingHom.copy_eq f g h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact ⟨CoheytingHom.comp_id f, fun g h => CoheytingHom.copy_eq f g h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact ⟨BiheytingHom.comp_id f, fun g h => BiheytingHom.copy_eq f g h⟩⟩

end GapHeytingMapIdentities.Proofs
