import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unique morphism between sheaves for the discrete topology.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteTopologyTerminalSheafArrows/article.tex --lean tests/GapDiscreteTopologyTerminalSheafArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteTopologyTerminalSheafArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteTopologyTerminalSheafArrows "article.tex" "fnv1a64:b184d307da64bedb" with GapDiscreteTopologyTerminalSheafArrows.vocabulary
