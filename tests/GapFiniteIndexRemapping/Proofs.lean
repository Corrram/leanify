import GapFiniteIndexRemapping.Article

namespace GapFiniteIndexRemapping.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,n,f,i,k⟩
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Fin2.fs ih⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,i⟩
  cases i <;> rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro f
  funext i
  cases i⟩

end GapFiniteIndexRemapping.Proofs
