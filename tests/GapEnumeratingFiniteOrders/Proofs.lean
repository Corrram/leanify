import GapEnumeratingFiniteOrders.Article

namespace GapEnumeratingFiniteOrders.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro n
  exact Finset.orderIsoColex.symm_apply_apply n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,v,d,s,f⟩
  let := v
  let := d
  exact (Numbering.prefixedEquiv s).symm_apply_apply f⟩

end GapEnumeratingFiniteOrders.Proofs
