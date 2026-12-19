import GapShortHomologyMaps.Article

namespace GapShortHomologyMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, S⟩
  intro Y k p
  exact S.liftHomology_ι k p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, S⟩
  intro Y k p
  exact S.π_descHomology k p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, S⟩
  intro Y k p
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, S⟩
  intro Y k p
  rfl⟩

end GapShortHomologyMaps.Proofs
