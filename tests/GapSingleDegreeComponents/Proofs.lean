import GapSingleDegreeComponents.Article

namespace GapSingleDegreeComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, i⟩
  classical
  intro A f h
  exact HomologicalComplex.mkHomToSingle_f (K := X) (j := i) f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, i⟩
  classical
  intro A f h
  exact HomologicalComplex.mkHomFromSingle_f (K := X) (j := i) f h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i⟩
  classical
  exact ((HomologicalComplex.homologyFunctorSingleIso V c i).app (X.X i)).hom_inv_id⟩

end GapSingleDegreeComponents.Proofs
