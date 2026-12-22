import GapReversedCarriers.Article

namespace GapReversedCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  change ∀ (M : Type) [AddMonoid M] (u v : AddOpposite M) (x y : M), x = u.unop ∧ y = v.unop → (u + v).unop = y + x
  rintro M _ u v x y ⟨rfl,rfl⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  change ∀ (X : AddCommGrpCat.{0}) (x : Σ Y : AddCommGrpCat.{0}, Y), x.1 = X → (⟨x.1,- -x.2⟩ : Σ Y : AddCommGrpCat.{0}, Y) = x
  intro X x _
  exact congrArg (Sigma.mk x.1) (neg_neg x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ I A ⟨d, t⟩ _ x _ ⟨h, rfl⟩
  let _ := d.rings
  let _ := d.algebras
  let _ := Classical.typeDecidableEq I
  change t = 1 at h
  subst t
  exact map_one (LinearAlgebra.FreeProduct.asPowersEquiv R d.A)⟩

end GapReversedCarriers.Proofs
