import GapAdicLiftComparisons.Article

namespace GapAdicLiftComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, s, A, a, I, f, ⟨c⟩, ⟨h⟩, n⟩
  exact IsAdicComplete.mkₐ_comp_liftAlgHom I f h n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, I, a, ⟨ha⟩, f, ⟨c⟩, ⟨h⟩, n⟩
  exact IsAdicComplete.StrictMono.mk_comp_liftRingHom I ha f h⟩

end GapAdicLiftComparisons.Proofs
