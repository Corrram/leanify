import GapImagesOfNonunitalAdjunction.Article

namespace GapImagesOfNonunitalAdjunction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  exact NonUnitalSubring.map_le_iff_le_comap⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.a
  let _ := D.b
  exact NonUnitalSubsemiring.map_le_iff_le_comap⟩

end GapImagesOfNonunitalAdjunction.Proofs
