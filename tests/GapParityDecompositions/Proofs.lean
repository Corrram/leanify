import GapParityDecompositions.Article

namespace GapParityDecompositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro n
  change (Nat.evenOddStrongRec (P := fun k => {a : ℕ // k = 2*a ∨ k = 2*a+1}) (fun a _ => ⟨a, Or.inl rfl⟩) (fun a _ => ⟨a, Or.inr rfl⟩) n).val = n / 2
  generalize Nat.evenOddStrongRec (P := fun k => {a : ℕ // k = 2*a ∨ k = 2*a+1}) _ _ n = q
  have h := q.property
  omega⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,s⟩
  exact inf_sSup_eq⟩

end GapParityDecompositions.Proofs
