import GapCartanRootSpaces.Article

namespace GapCartanRootSpaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ d
  let _ := d.property.1
  let _ := d.property.2
  exact LieAlgebra.zeroRootSubalgebra_eq_of_is_cartan R L d.val⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ b x _
  let d := x.1
  let _ := d.property.1
  let _ := d.property.2
  exact (LieAlgebra.rootSpace d.val x.2).zero_mem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ b x _
  let d := x.1
  let _ := d.property.1
  let _ := d.property.2
  exact ⟨0,(LieAlgebra.corootSpace (H := d.val) x.2).zero_mem,rfl⟩⟩

end GapCartanRootSpaces.Proofs
