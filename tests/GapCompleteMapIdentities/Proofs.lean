import GapCompleteMapIdentities.Article

namespace GapCompleteMapIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  exact ⟨CompleteLatticeHom.comp_id f, fun g h => CompleteLatticeHom.copy_eq f g h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, l, f⟩
  exact ⟨InfHom.comp_id f, fun g h => InfHom.copy_eq f g h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, l, f⟩
  exact ⟨SupHom.comp_id f, fun g h => SupHom.copy_eq f g h⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L, l, f⟩
  exact ⟨LatticeHom.comp_id f, fun g h => LatticeHom.copy_eq f g h⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨L, l, f⟩
  exact ⟨InfTopHom.comp_id f, fun g h => InfTopHom.copy_eq f g h⟩⟩

end GapCompleteMapIdentities.Proofs
