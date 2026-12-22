import GapInductiveIndexArithmetic.Article

namespace GapInductiveIndexArithmetic.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,i,k⟩
  constructor
  · induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  · induction i with
    | fz => exact ⟨rfl,rfl⟩
    | fs j ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,i⟩
  refine ⟨?_, Fin2.ofFin_toFin i⟩
  induction i with
  | fz => rfl
  | fs j ih => exact congrArg (Option.map Fin2.fs) ih⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro n
  refine ⟨?_, rfl⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih⟩

end GapInductiveIndexArithmetic.Proofs
