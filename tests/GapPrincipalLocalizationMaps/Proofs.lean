import GapPrincipalLocalizationMaps.Article

namespace GapPrincipalLocalizationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact (IsLocalization.atOne R (Localization.Away (1 : R))).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ u h
  exact (congrArg (IsLocalization.atOne R (Localization.Away (1 : R))).symm h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x a b u _ h
  change algebraMap R (Localization.Away u.1) b = u.2 at h
  change algebraMap R (Localization.Away (a * u.1)) b = IsLocalization.Away.awayToAwayLeft u.1 a u.2
  rw [← h, IsLocalization.Away.awayToAwayLeft_eq]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ u t ht b hb
  subst t b
  rfl⟩

end GapPrincipalLocalizationMaps.Proofs
