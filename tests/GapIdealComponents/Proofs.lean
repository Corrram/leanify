import GapIdealComponents.Article

namespace GapIdealComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  let _ := Classical.decEq d.1
  let _ := d.2.1.property.chooseDecomposition
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d
  let _ := Classical.decEq d.1
  let _ := d.2.1.property.chooseDecomposition
  intro h
  have p := (DirectSum.decompose d.2.1.val 1 d.2.2).property
  change d.2.1.val d.2.2 = ⊥ at h
  exact h.le p⟩

end GapIdealComponents.Proofs
