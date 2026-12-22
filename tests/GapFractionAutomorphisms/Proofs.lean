import GapFractionAutomorphisms.Article

namespace GapFractionAutomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ f x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ f x
  let _ := f.2.1
  let _ := f.2.2.1
  exact (IsFractionRing.fieldEquivOfAlgEquiv f.1 (FractionRing R) (FractionRing R) f.2.2.2).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ _ f x h
  change f = 1 at h
  subst f
  exact DFunLike.congr_fun (map_one (IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R))) x⟩

end GapFractionAutomorphisms.Proofs
