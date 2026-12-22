import GapFiniteEulerFactors.Article

namespace GapFiniteEulerFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,t,f⟩
  ext n
  have he := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f (fun m => Filter.eventually_cofinite.mpr (Set.toFinite _)) n
  obtain ⟨s,hs⟩ := Filter.eventually_atTop.1 he
  exact (hs Finset.univ (Finset.subset_univ s)).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,n,⟨h⟩⟩
  change (if n = 0 then 0 else f n) = _
  simp [h.ne']⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨N,⟨h⟩,χ⟩
  exact χ.isMultiplicative_zetaMul⟩

end GapFiniteEulerFactors.Proofs
