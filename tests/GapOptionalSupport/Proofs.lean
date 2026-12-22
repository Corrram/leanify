import GapOptionalSupport.Article

namespace GapOptionalSupport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  exact Finsupp.optionElim_some f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,f⟩
  exact Finsupp.support_indicator_subset (s := s) (f := fun i _ => f i)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro s
  exact Finset.eraseNone_insertNone s⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨a,b⟩
  intro z
  cases a <;> cases b <;> simp [Option.map₂]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨a,d,f⟩
  cases a <;> rfl⟩

end GapOptionalSupport.Proofs
