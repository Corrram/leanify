import GapGenericPolynomialEvaluations.Article

namespace GapGenericPolynomialEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,J,t,d,m,f,i⟩
  exact FirstOrder.Ring.lift_genericPolyMap m f i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,I,x⟩
  rfl⟩

end GapGenericPolynomialEvaluations.Proofs
