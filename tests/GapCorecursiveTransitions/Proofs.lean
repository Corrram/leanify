import GapCorecursiveTransitions.Article

namespace GapCorecursiveTransitions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,x⟩
  simp only [Computation.Corec.f]
  cases f x <;> simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,x⟩
  simp only [Stream'.Seq.Corec.f]
  cases f x <;> simp⟩

end GapCorecursiveTransitions.Proofs
