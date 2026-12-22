import GapFirstOrderClosure.Article

namespace GapFirstOrderClosure.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨⟨L, M, s⟩, S⟩
  exact congrArg (fun T : L.Substructure M => (⟨⟨L, M, s⟩, T⟩ : FirstOrderSubobject)) ((FirstOrder.Language.Substructure.gi L M).l_u_eq S)⟩

end GapFirstOrderClosure.Proofs
