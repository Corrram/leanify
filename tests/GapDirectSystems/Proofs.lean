import GapDirectSystems.Article

namespace GapDirectSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.coherent
  obtain ⟨i, x, h⟩ := DirectLimit.exists_eq_mk d.map z
  exact ⟨i, x, h.symm⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.coherent
  rintro i j h ⟨x, hx⟩
  exact ⟨d.map i j h x, (DirectLimit.mk_apply (f := d.map) i j x h).trans hx⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.str0
  let _ := Classical.typeDecidableEq I
  exact AddCommGroup.DirectLimit.induction_on z fun i x => ⟨i, x, rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.str0
  let _ := Classical.typeDecidableEq I
  rintro i j h ⟨x, hx⟩
  exact ⟨d.map i j h x, (AddCommGroup.DirectLimit.of_f (G := d.F) (f := d.map) h x).trans hx⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.str0
  exact Ring.DirectLimit.exists_of z⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.str0
  rintro i j h ⟨x, hx⟩
  exact ⟨d.map i j h x, (Ring.DirectLimit.of_f (G := d.F) (f := fun i j h => d.map i j h) h x).trans hx⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro R _ I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.str0
  let _ := d.str1
  let _ := Classical.typeDecidableEq I
  exact Module.DirectLimit.exists_of z⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ I _ D ⟨d, z⟩ _
  let _ := d.inhabited
  let _ := d.directed
  let _ := d.str0
  let _ := d.str1
  let _ := Classical.typeDecidableEq I
  rintro i j h ⟨x, hx⟩
  exact ⟨d.map i j h x, (Module.DirectLimit.of_f (f := d.map) (hij := h) (x := x)).trans hx⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro R _ P x _ rfl
  exact P.hasMap_X.1⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro R _ P x _ rfl
  exact P.hasMap_X.2⟩

end GapDirectSystems.Proofs
