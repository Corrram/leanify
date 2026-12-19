import GapMarkedFreeAssignments.Article

namespace GapMarkedFreeAssignments.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ x
  let p : Module.Presentation.{0,0} R (x.1 →₀ R) := Module.presentationFinsupp R x.1
  let y : p.toRelations.Solution M := { var := x.2.2, linearCombination_var_relation := fun i => PEmpty.elim i }
  let _ : IsEmpty p.R := ⟨fun i => PEmpty.elim i⟩
  exact (Module.Relations.solutionFinsupp.isPresentationCore p.toRelations).desc_var y x.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ x
  let p : Module.Presentation.{0,0} R (x.1 →₀ R) := Module.presentationFinsupp R x.1
  let y : p.toRelations.Solution M := { var := x.2.2, linearCombination_var_relation := fun i => PEmpty.elim i }
  exact p.toIsPresentation.desc_var y x.2.1⟩

end GapMarkedFreeAssignments.Proofs
