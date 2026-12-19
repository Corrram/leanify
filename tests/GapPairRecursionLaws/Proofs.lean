import GapPairRecursionLaws.Article

namespace GapPairRecursionLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,a,b⟩
  intro h F
  exact Prod.GameAdd.recursion_eq (C := fun _ _ => ℕ) h h F a b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,a,b⟩
  intro h F
  exact Sym2.GameAdd.recursion_eq (C := fun _ _ => ℕ) h F a b⟩

end GapPairRecursionLaws.Proofs
