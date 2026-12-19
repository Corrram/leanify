import GapLanguageTransports.Article

namespace GapLanguageTransports.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,M,e,x⟩
  exact (e.trans (LEquiv.refl M)).onTerm.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,M,n,e,x⟩
  exact (e.trans (LEquiv.refl M)).onBoundedFormula.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,M,e,x⟩
  exact (e.trans (LEquiv.refl M)).onFormula.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L,M,e,x⟩
  exact (e.trans (LEquiv.refl M)).onSentence.symm_apply_apply x⟩

end GapLanguageTransports.Proofs
