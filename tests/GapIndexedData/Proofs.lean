import GapIndexedData.Article

/-! # Tensor products of families, presentations and Hahn sums -/

namespace GapIndexedData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ I M x _ i hi
  exact (PiTensorProduct.tprod R (s := fun j => (x.1 j : Type))).map_coord_zero (m := x.2) i hi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ I M x _ t _ rfl
  exact ⟨x.2, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ A _ _ p ⟨hi, hj⟩
  exact p.2.2.finitePresentation_of_isFinite⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ A _ _ p
  let fin := p.2.1.property
  exact isUnitIn_univ.mpr p.2.2.jacobian_isUnit⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ A _ _ p hp
  let fin : Finite p.1 := hp
  exact ⟨hp, Finite.of_injective _ p.2.2.map_inj⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro R _ G _ f g i rfl hi
  exact HahnSeries.SummableFamily.support_hsum_subset (s := f.2) hi⟩

end GapIndexedData.Proofs
