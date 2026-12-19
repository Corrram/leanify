import GapModularFormCriteria.Article

namespace GapModularFormCriteria.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,G,K,h,i⟩
  intro k g x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨Γ,k,f⟩
  intro h b z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨Γ,k,f⟩
  intro h b z
  rfl⟩

end GapModularFormCriteria.Proofs
