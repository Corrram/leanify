import GapDiscreteReindexings.Article

namespace GapDiscreteReindexings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,e,s⟩
  exact (Sym.equivCongr e).symm_apply_apply s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,i⟩
  cases i <;> rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨z,n⟩
  rfl⟩

end GapDiscreteReindexings.Proofs
