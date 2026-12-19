import GapWeierstrassQuotients.Article

namespace GapWeierstrassQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _
  let d := x.1
  let _ := d.2.property.1
  exact congrArg (Sigma.mk d) ((d.2.property.2.algEquivQuotient).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _ h
  let d := x.1
  let _ := d.2.property.1
  exact (congrArg (d.2.property.2.algEquivQuotient).symm h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ _ b x _
  let d := x.1
  let _ := d.property.1
  exact congrArg (Sigma.mk d) ((d.val.algEquivQuotientWeierstrassDistinguished d.property.2).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ _ b x _ h
  let d := x.1
  let _ := d.property.1
  exact (congrArg (d.val.algEquivQuotientWeierstrassDistinguished d.property.2).symm h).trans (map_zero _)⟩

end GapWeierstrassQuotients.Proofs
