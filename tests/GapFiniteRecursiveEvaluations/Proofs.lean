import GapFiniteRecursiveEvaluations.Article

namespace GapFiniteRecursiveEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,h⟩
  exact Finset.strongInductionOn_eq (p := fun _ => ℕ) s h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,s,h⟩
  exact Finset.strongDownwardInduction_eq (p := fun _ => ℕ) (n := n) h s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨s,h⟩
  exact Multiset.strongInductionOn_eq (p := fun _ => ℕ) s h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n,s,h⟩
  exact Multiset.strongDownwardInduction_eq (p := fun _ => ℕ) (n := n) h s⟩

end GapFiniteRecursiveEvaluations.Proofs
