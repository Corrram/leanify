import GapModuleDirectLimitInclusions.Article

namespace GapModuleDirectLimitInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ I _ D x _
  rfl⟩

set_option maxHeartbeats 800000 in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ I _ D x _
  let d := x.1
  let _ := d.str0
  let _ := d.str1
  let _ := Classical.typeDecidableEq I
  let _ := d.coherent
  exact congrArg (fun z => (⟨d, z⟩ : ModuleDiagramLimit R I)) (congrArg (fun g => ModuleCat.Hom.hom g x.2.2) ((ModuleCat.directLimitIsColimit d.F d.map).fac (ModuleCat.directLimitCocone d.F d.map) x.2.1))⟩

end GapModuleDirectLimitInclusions.Proofs
