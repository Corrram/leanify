import GapCoproductLetters.Article

namespace GapCoproductLetters.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ I x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ I x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ I x
  exact Monoid.CoprodI.NeWord.prod_singleton (M := fun _ : I => M) (i := x.1) x.2.val x.2.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ I x
  exact Monoid.CoprodI.lift_of (M := fun _ : I => M) x.1 (i := x.2.1) x.2.2⟩

end GapCoproductLetters.Proofs
