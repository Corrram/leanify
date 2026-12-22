import GapLocalizationTransport.Article

namespace GapLocalizationTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact congrArg (Sigma.mk d) ((IsLocalization.algEquivOfAlgEquiv (Localization d.2.2.2.2.2) (Localization (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) d.2.2.2.2.1 (M := d.2.2.2.2.2) (T := (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) rfl).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ b x _ hx
  let d := x.1
  let _ := d.2.2.1
  let _ := d.2.2.2.1
  exact (congrArg (IsLocalization.algEquivOfAlgEquiv (Localization d.2.2.2.2.2) (Localization (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) d.2.2.2.2.1 (M := d.2.2.2.2.2) (T := (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) rfl).symm hx).trans (map_zero _)⟩

end GapLocalizationTransport.Proofs
