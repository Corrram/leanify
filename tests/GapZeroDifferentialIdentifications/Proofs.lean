import GapZeroDifferentialIdentifications.Article

namespace GapZeroDifferentialIdentifications.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h p
  exact (X.iCyclesIso i j h p).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h p
  exact (X.isoHomologyι i j h p).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h p
  exact (X.pOpcyclesIso j i h p).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h p
  exact (X.isoHomologyπ j i h p).hom_inv_id⟩

end GapZeroDifferentialIdentifications.Proofs
