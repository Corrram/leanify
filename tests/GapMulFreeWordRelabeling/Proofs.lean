import GapMulFreeWordRelabeling.Article

namespace GapMulFreeWordRelabeling.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  rcases x with ⟨e, y⟩
  change FreeMonoid.recOn (motive := fun _ => FreeMonoid X) y 1 (fun a _ r => FreeMonoid.of (e a) * r) = FreeMonoid.map e y
  induction y using FreeMonoid.recOn <;> simp [*]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x
  exact FreeMonoid.equivWithOneFreeSemigroup.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x
  induction x using FreeMonoid.casesOn <;> rfl⟩

end GapMulFreeWordRelabeling.Proofs
