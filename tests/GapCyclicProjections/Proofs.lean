import GapCyclicProjections.Article

namespace GapCyclicProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hne⟩, ⟨hi⟩⟩
  exact Rep.FiniteCyclicGroup.groupHomologyπEven_eq_zero_iff V g hg i hi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hi⟩⟩
  exact Rep.FiniteCyclicGroup.groupHomologyπOdd_eq_zero_iff V g hg i hi⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hne⟩, ⟨hi⟩⟩
  exact Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff V g hg i hi⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hi⟩⟩
  exact Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff V g hg i hi⟩

end GapCyclicProjections.Proofs
