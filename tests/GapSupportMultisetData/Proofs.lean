import GapSupportMultisetData.Article

namespace GapSupportMultisetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X f
  exact f.1.support.nodup⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X f x a ha s
  intros
  subst_vars
  exact (show f.2 ∈ f.1.support from Finsupp.mem_support_iff.mpr (ne_of_gt (by assumption)))⟩

end GapSupportMultisetData.Proofs
