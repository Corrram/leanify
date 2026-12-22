import GapWeierstrassDivision.Article

namespace GapWeierstrassDivision.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  let _ := d.2.property.1
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d
  let _ := d.2.property.1
  intro g q r hg hq hr
  subst g q r
  exact (d.2.property.2.isWeierstrassDivisionAt_div_mod d.2.val.2).eq_mul_add⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d
  let _ := d.2.property.1
  intro h
  change d.2.val.2 = 0 at h
  change d.2.property.2.div d.2.val.2 = 0
  rw [h,d.2.property.2.div_zero]⟩

end GapWeierstrassDivision.Proofs
