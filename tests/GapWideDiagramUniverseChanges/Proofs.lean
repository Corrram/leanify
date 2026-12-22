import GapWideDiagramUniverseChanges.Article

namespace GapWideDiagramUniverseChanges.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,x⟩
  exact ((WidePullbackShape.uliftEquivalence (J := J)).counitIso.app x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,x⟩
  exact ((WidePushoutShape.uliftEquivalence (J := J)).counitIso.app x).hom_inv_id⟩

end GapWideDiagramUniverseChanges.Proofs
