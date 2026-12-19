import GapPartialSchemeIdentities.Article

namespace GapPartialSchemeIdentities.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,e,b⟩
  change (X.topIso.hom ≫ e.hom ≫ Y.topIso.inv) ≫ Y.topIso.hom ≫ b = X.topIso.hom ≫ e.hom ≫ b
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,S,a⟩
  exact Category.id_comp _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,h⟩
  rfl⟩

end GapPartialSchemeIdentities.Proofs
