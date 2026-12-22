import GapGraphIncidenceEntries.Article

namespace GapGraphIncidenceEntries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  intro x h
  exact (SimpleGraph.incMatrix_apply_eq_one_iff (R := ℝ) x.2.1 (a := x.2.2.1) (e := x.2.2.2)).mpr h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  intro x h
  exact (SimpleGraph.incMatrix_apply_eq_one_iff (R := ℝ) x.2.1 (a := x.2.2.1) (e := x.2.2.2)).mp h⟩

end GapGraphIncidenceEntries.Proofs
