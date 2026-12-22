import GapCoproductWordHeads.Article

namespace GapCoproductWordHeads.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ I x i
  classical
  exact (Monoid.CoprodI.Word.equivPair (M := fun _ : I => M) i).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ I x
  classical
  exact dite_eq_right x.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ I x
  induction x using Monoid.CoprodI.Word.consRecOn with
  | empty => rfl
  | cons i m w h1 h2 ih => rw [Monoid.CoprodI.Word.consRecOn_cons, Monoid.CoprodI.Word.prod_cons, ih]⟩

end GapCoproductWordHeads.Proofs
