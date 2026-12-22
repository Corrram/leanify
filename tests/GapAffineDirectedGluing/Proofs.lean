import GapAffineDirectedGluing.Article

namespace GapAffineDirectedGluing.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  apply X.directedAffineCover.hom_ext
  intro i
  apply X.directedAffineCover.map_glueMorphismsOfLocallyDirected
  intros
  rw [← Category.assoc,Scheme.Cover.trans_map]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,X,Y,f⟩
  apply Over.OverMorphism.ext
  apply X.left.directedAffineCover.hom_ext
  intro i
  apply Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left
  intros
  rw [← Category.assoc,Scheme.Cover.trans_map]⟩

end GapAffineDirectedGluing.Proofs
