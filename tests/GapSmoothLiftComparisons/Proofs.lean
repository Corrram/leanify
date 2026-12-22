import GapSmoothLiftComparisons.Article

namespace GapSmoothLiftComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, a, ⟨s⟩, B, b, I, ⟨h⟩, f⟩
  exact Algebra.FormallySmooth.comp_lift I h f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, a, ⟨s⟩, B, b, C, c, g, ⟨h⟩, ⟨k⟩, f⟩
  exact Algebra.FormallySmooth.comp_liftOfSurjective f g h k⟩

end GapSmoothLiftComparisons.Proofs
