import GapOreFractionProducts.Article

namespace GapOreFractionProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  let _ := d.2.1
  let z := d.2.2
  exact (OreLocalization.oreDivMulChar' z.1 z.2.1 z.2.2.1 z.2.2.2).2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d
  let _ := d.2.1
  let _ := d.2.2.2.1
  let z := d.2.2.2.2
  exact (OreLocalization.oreDivSMulChar' z.1 z.2.1 z.2.2.1 z.2.2.2).2.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d
  let _ := d.2.1
  let z := d.2.2
  exact (AddOreLocalization.oreSubAddChar' z.1 z.2.1 z.2.2.1 z.2.2.2).2.2.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ d
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ d
  let _ := d.2.1
  let _ := d.2.2.2.1
  let z := d.2.2.2.2
  exact (AddOreLocalization.oreSubVAddChar' z.1 z.2.1 z.2.2.1 z.2.2.2).2.2.2⟩

end GapOreFractionProducts.Proofs
