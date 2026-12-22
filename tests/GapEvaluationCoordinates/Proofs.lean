import GapEvaluationCoordinates.Article

namespace GapEvaluationCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ f
  let e := (Polynomial.aevalEquiv R A)
  let g := (Polynomial.aevalAevalEquiv R A)
  change g (e.symm (e (g.symm f).1), e.symm (e (g.symm f).2)) = f
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact g.apply_symm_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  let e := (Polynomial.aevalEquiv R A)
  let g := (Polynomial.aevalAevalEquiv R A)
  change e.symm (e (g.symm (g (e.symm x.1,e.symm x.2))).1) = e.symm x.1
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩

end GapEvaluationCoordinates.Proofs
