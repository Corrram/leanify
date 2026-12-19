import GapCoreMonoidalIdentityComparison.Article

namespace GapCoreMonoidalIdentityComparison.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y⟩
  exact ((CategoryTheory.Functor.CoreMonoidal.mk' (F := 𝟭 C) (Iso.refl _) (fun _ _ => Iso.refl _)).μIso X Y).hom_inv_id⟩

end GapCoreMonoidalIdentityComparison.Proofs
