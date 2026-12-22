import GapMonoidProductMaps.Article

namespace GapMonoidProductMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  let _ := x.2.1
  let _ := Classical.decEq x.1
  exact congrArg (fun y => (⟨x.1,x.2.1,x.2.2.1,y⟩ : MultiplicativePiHom M)) ((Pi.monoidHomMulEquiv (fun i => ↥(x.2.2.1 i)) M).symm_apply_apply x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  let _ := x.2.1
  let _ := Classical.decEq x.1
  exact congrArg (fun y => (⟨x.1,x.2.1,x.2.2.1,y⟩ : AdditivePiHom M)) ((Pi.addMonoidHomAddEquiv (fun i => ↥(x.2.2.1 i)) M).symm_apply_apply x.2.2.2)⟩

end GapMonoidProductMaps.Proofs
