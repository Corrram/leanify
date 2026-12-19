import GapOrderInterpretations.Article

namespace GapOrderInterpretations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, i, M, r, o, h, s⟩ e
  let : FirstOrder.Language.order.OrderedStructure M := h.down
  let : (FirstOrder.Language.orderLHom L).IsExpansionOn M := e
  change L.OrderedStructure M
  infer_instance⟩

end GapOrderInterpretations.Proofs
