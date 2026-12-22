import GapPushoutArrowTransport.Article

namespace GapPushoutArrowTransport.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits Opposite

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,a,b,d,e,x,y⟩
  exact (Functor.PushoutObjObj.ι_iso_of_iso_left x y e).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,a,b,d,e,x,y⟩
  exact (Functor.PushoutObjObj.ι_iso_of_iso_right x y e).hom_inv_id⟩

end GapPushoutArrowTransport.Proofs
