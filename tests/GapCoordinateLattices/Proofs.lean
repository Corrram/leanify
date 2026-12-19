import GapCoordinateLattices.Article

namespace GapCoordinateLattices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I _ d
  let _ := Fintype.ofFinite I
  let _ := d.discrete
  let _ := d.full
  exact ZLattice.covolume_pos d.L MeasureTheory.volume⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I _ d
  let _ := Fintype.ofFinite I
  let _ := d.discrete
  let _ := d.full
  exact ZLattice.tsumNormRPowBound_pos d.L⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro I _ d
  let _ := Fintype.ofFinite I
  let _ := d.discrete
  let _ := d.full
  exact ZLattice.normBound_pos (IsZLattice.basis d.L)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro I _ d
  exact (FullLatticeRealBasis (ChosenCoordinateBasis d)).linearIndependent⟩

end GapCoordinateLattices.Proofs
