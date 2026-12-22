import GapSignedDifferences.Article

namespace GapSignedDifferences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  exact sign_eq_one_iff.trans sub_pos⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  exact sign_eq_neg_one_iff.trans sub_neg⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨a,b⟩
  exact sign_eq_zero_iff.trans sub_eq_zero⟩

end GapSignedDifferences.Proofs
