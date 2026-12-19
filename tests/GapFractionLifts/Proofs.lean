import GapFractionLifts.Article

namespace GapFractionLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, ⟨hd⟩, f, x⟩
  exact (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing R) (L := FractionRing R) f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, ⟨hd⟩, f, ⟨hf⟩, x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, ⟨hd⟩, x⟩
  exact (IsFractionRing.algEquiv R (FractionRing R) (FractionRing (FractionRing R))).symm_apply_apply x⟩

end GapFractionLifts.Proofs
