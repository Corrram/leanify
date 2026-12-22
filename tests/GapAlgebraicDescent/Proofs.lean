import GapAlgebraicDescent.Article

namespace GapAlgebraicDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A d _
  let _ := d.1.2.1
  exact d.2.isPivotedBy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  let _ := x.ringA
  let _ := x.ringB
  let _ := x.algA
  let _ := x.algB
  exact x.eqv.linear⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M _ _ D s _ u _
  have he : u.2.desc u.1.2 = LinearMap.id := u.2.postcomp_injective (u.2.postcomp_desc u.1.2)
  rw [he]
  exact Function.injective_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ A _ _ P u _ r ⟨rfl,rfl⟩
  change algebraMap P.Ring A (algebraMap R P.Ring 0) = 0
  simp⟩

end GapAlgebraicDescent.Proofs
