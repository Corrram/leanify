import GapAddFreeWordRelabeling.Article

namespace GapAddFreeWordRelabeling.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  rcases x with ⟨e, y⟩
  change FreeAddMonoid.recOn (motive := fun _ => FreeAddMonoid X) y 0 (fun a _ r => FreeAddMonoid.of (e a) + r) = FreeAddMonoid.map e y
  induction y using FreeAddMonoid.recOn <;> simp [*]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x
  exact FreeAddMonoid.equivWithZeroFreeAddSemigroup.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x
  induction x using FreeAddMonoid.casesOn <;> rfl⟩

end GapAddFreeWordRelabeling.Proofs
