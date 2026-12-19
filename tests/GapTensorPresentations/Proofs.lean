import GapTensorPresentations.Article

namespace GapTensorPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  rcases x with ⟨⟨A,B,C,φ,hφ⟩,y⟩
  intro h
  change y = 0 at h
  subst y
  exact map_zero hφ.equiv.symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _
  rcases x with ⟨⟨A,B,C,φ,hφ⟩,y⟩
  intro h
  change y = 0 at h
  subst y
  exact map_zero hφ.equiv⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  rcases x with ⟨⟨A,B,C,φ,hφ⟩,f⟩
  intro e
  change f = φ at e
  subst f
  change hφ.lift φ = LinearMap.id
  ext y
  exact hφ.equiv.apply_symm_apply y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x _
  rcases x with ⟨⟨A,B,C,φ,hφ⟩,f⟩
  intro e
  change f = (LinearMap.id,LinearMap.id) at e
  subst f
  exact hφ.map_id⟩

end GapTensorPresentations.Proofs
