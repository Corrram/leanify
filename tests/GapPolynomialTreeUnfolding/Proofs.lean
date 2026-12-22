import GapPolynomialTreeUnfolding.Article

namespace GapPolynomialTreeUnfolding.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,f,n⟩
  exact PFunctor.M.dest_corec f n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F,r,⟨x,y⟩,h,e⟩
  let _ : Nonempty (PFunctor.M F) := ⟨x⟩
  exact PFunctor.M.eq_of_bisim r h x y e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨P,Q,x⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n,m,P,Q,x⟩
  exact MvPFunctor.comp.mk_get x⟩

end GapPolynomialTreeUnfolding.Proofs
