import GapRecursionBases.Article

namespace GapRecursionBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n, f⟩
  exact Nat.Primrec'.prim_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n, m, f⟩
  exact Nat.Primrec'.vec_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n, f⟩
  exact Nat.Partrec'.part_iff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n, m, f⟩
  exact Nat.Partrec'.vec_iff⟩

end GapRecursionBases.Proofs
