import GapRepresentationMaps.Article

namespace GapRepresentationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ X Y f _
  exact ⟨f.2.2.toLinearEquiv.bijective,f.2.2.toLinearEquiv.symm.bijective⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ G _ X S _ U _ rfl g v hv
  exact S.2.apply_mem_toSubmodule g hv⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ _ _ G _ X g
  exact (X.ρ g).continuous⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ _ _ G _ X Y e _
  exact ⟨e.2.2.toContinuousLinearEquiv.continuous,e.2.2.toContinuousLinearEquiv.symm.continuous⟩⟩

end GapRepresentationMaps.Proofs
