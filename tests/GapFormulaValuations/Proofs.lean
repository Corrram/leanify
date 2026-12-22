import GapFormulaValuations.Article

namespace GapFormulaValuations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, s, X, n, p, q, v, w⟩ h e
  have t := (FirstOrder.Language.BoundedFormula.realize_iff (φ := p) (ψ := q) (v := v) (xs := w)).mp h
  exact t.mp e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, M, s, X, n, p, q, v, w⟩ h e
  have t := (FirstOrder.Language.BoundedFormula.realize_iff (φ := p) (ψ := q) (v := v) (xs := w)).mp h
  exact (FirstOrder.Language.BoundedFormula.realize_not (φ := q) (v := v) (xs := w)).mpr (fun y => (FirstOrder.Language.BoundedFormula.realize_not (φ := p) (v := v) (xs := w)).mp e (t.mpr y))⟩

end GapFormulaValuations.Proofs
