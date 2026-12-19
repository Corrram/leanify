import GapAlgebraAutomorphismMaps.Article

namespace GapAlgebraAutomorphismMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ f
  exact f.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ f
  exact congrArg (fun y => (⟨f.1,y⟩ : BundledAlgebraAuto R)) ((AlgEquiv.algHomUnitsEquiv R f.1).apply_symm_apply f.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ f
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ f
  rfl⟩

end GapAlgebraAutomorphismMaps.Proofs
