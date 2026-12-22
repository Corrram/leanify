import GapResidueFieldEvaluations.Article

namespace GapResidueFieldEvaluations.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,x⟩
  exact Scheme.Hom.residueDegree_id x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,x⟩
  exact Scheme.Γevaluation_naturality f x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,x,y,h⟩
  exact Iso.hom_inv_id _⟩

end GapResidueFieldEvaluations.Proofs
