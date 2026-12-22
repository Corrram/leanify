import GapFactorSetMembership.Article

namespace GapFactorSetMembership.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,p,h⟩
  simp only [Associates.FactorSetMem,dite_eq_left h]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro p
  by_cases h : Irreducible p <;> simp only [Associates.FactorSetMem,h,dite_eq_left,dite_eq_right,not_false_eq_true,Associates.BfactorSetMem,iff_self]⟩

end GapFactorSetMembership.Proofs
