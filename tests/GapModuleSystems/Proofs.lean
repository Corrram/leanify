import GapModuleSystems.Article

namespace GapModuleSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ D i _ x _ rfl
  exact congrArg (Sigma.mk i.1) (neg_neg (i.1.toQuotient (Finsupp.single i.2 1)))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ D ⟨d, j⟩ _
  exact d.toQuotient_relation j⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ M _ _ D s _ ⟨t, h⟩ he
  change t = s at he
  subst s
  exact h.isPresentation⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ M _ _ P L _
  let _ := L.addN
  let _ := L.modN
  exact L.lifts.π_lift⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ M _ _ C ⟨c, x⟩ _
  exact congrArg (Sigma.mk c) (neg_neg x)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro R _ I A ⟨d, t⟩ _ x _ ⟨h, rfl⟩
  let _ := d.rings
  let _ := d.algebras
  let _ := Classical.typeDecidableEq I
  change t = 1 at h
  subst t
  exact map_one (LinearAlgebra.FreeProduct.mkAlgHom R d.A)⟩

end GapModuleSystems.Proofs
