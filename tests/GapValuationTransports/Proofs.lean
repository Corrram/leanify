import GapValuationTransports.Article

namespace GapValuationTransports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, Γ, g, v, S, ⟨h⟩, x⟩
  exact v.extendToLocalization_apply_map_apply h _ x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, v, w, a, ⟨h⟩, x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, K, k, a, ⟨d⟩, ⟨v⟩, ⟨f⟩, x⟩
  exact (IsDiscreteValuationRing.equivValuationSubring (A := A) (K := K)).symm_apply_apply x⟩

end GapValuationTransports.Proofs
