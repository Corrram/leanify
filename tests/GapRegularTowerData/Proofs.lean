import GapRegularTowerData.Article

namespace GapRegularTowerData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  exact_mod_cast (WeakRegularTowerModuleStages a).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro a
  exact_mod_cast (WeakRegularTowerSimultaneousStages a).property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro a
  exact_mod_cast (RegularTowerModuleStages a).property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro a
  exact_mod_cast (RegularTowerSimultaneousStages a).property⟩

end GapRegularTowerData.Proofs
