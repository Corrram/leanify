import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The terminal object functor maps inclusions to the chosen lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalDiagramFunctorMaps/article.tex --lean tests/GapTerminalDiagramFunctorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalDiagramFunctorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalDiagramFunctorMaps "article.tex" "fnv1a64:d48f41989efafa94" with GapTerminalDiagramFunctorMaps.vocabulary
