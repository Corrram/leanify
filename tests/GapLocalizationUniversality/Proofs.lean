import GapLocalizationUniversality.Article

namespace GapLocalizationUniversality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ S _ _ d
  let _ := d.property
  exact map_one (algebraMap R S)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ S _ _ d x y h
  let _ := d.property
  exact (IsLocalization.algEquiv d.val S (Localization d.val)).injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ S _ _ d I
  let _ := d.property
  exact (IsLocalization.orderEmbedding d.val S I.i).zero_mem⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ S _ _ d f _
  let _ := f.1.property
  intro h hh
  rw [hh]
  exact map_one (IsLocalization.lift (g := f.2.val) f.2.property : S →+* S)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ S _ _ d f _
  let _ := f.1.property
  intro h hh
  rw [hh]
  exact map_one (IsLocalization.map S f.2.val f.2.property : S →+* S)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ S _ _ d
  let _ := d.val.property
  intro h hh
  rw [hh]
  exact map_one (IsLocalization.atUnits (S := S) R d.val.val d.property).symm⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ S _ _ d x y h k
  let _ := d.property
  exact (IsLocalization.atUnits (S := S) R d.val h).injective k⟩

end GapLocalizationUniversality.Proofs
