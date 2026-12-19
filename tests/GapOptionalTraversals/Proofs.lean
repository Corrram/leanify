import GapOptionalTraversals.Article

namespace GapOptionalTraversals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,t,a,f⟩
  intro h
  rw [List.Vector.mmap_cons,h]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,f⟩
  cases a with
  | none => simp [Option.traverse,Option.mapA]
  | some x => cases h : f x <;> simp [Option.traverse,Option.mapA,h]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro a
  exact EReal.recENNReal_coe_ennreal (motive := fun _ => ENNReal) id _ a⟩

end GapOptionalTraversals.Proofs
