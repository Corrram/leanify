import GapLieTracePairings.Article

namespace GapLieTracePairings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  let _ := d.2.1
  let _ := d.2.2.val
  exact LieModule.traceForm_lieInvariant R d.1 d.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d
  let _ := d.2.1
  let _ := d.2.2.val
  exact LieModule.traceForm_isSymm R d.1 d.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ d
  let _ := d.2.val
  let _ := d.2.property.1
  exact LieModule.traceForm_lieInvariant R L d.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ L _ _ d
  let _ := d.2.val
  let _ := d.2.property.1
  exact LieModule.traceForm_isSymm R L d.1⟩

end GapLieTracePairings.Proofs
