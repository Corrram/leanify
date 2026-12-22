import GapComplexConnectingMaps.Article

namespace GapComplexConnectingMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, T⟩
  intro d h n
  exact CochainComplex.homologyδOfTriangle_homologyMap T h n (n+1) rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, S⟩
  intro d h Y n
  exact map_zero (CategoryTheory.Abelian.Ext.δ (Y := Y) h n (n+1) rfl)⟩

end GapComplexConnectingMaps.Proofs
