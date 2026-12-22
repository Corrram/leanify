import GapWidePullbackPresentations.Article

namespace GapWidePullbackPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,X,Y,f,s,t,e,⟨h⟩⟩
  exact (WidePullbackCone.ext (s := s) (t := t) e h.1 h.2).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,X,Y,f,s,e,x⟩
  exact (WidePullbackCone.reindexIsLimitEquiv s e).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,I,X,Y,f,s,h,t⟩
  rfl⟩

end GapWidePullbackPresentations.Proofs
