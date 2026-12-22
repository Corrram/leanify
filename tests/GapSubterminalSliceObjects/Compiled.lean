import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The terminal slice description of a subterminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubterminalSliceObjects/article.tex --lean tests/GapSubterminalSliceObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubterminalSliceObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubterminalSliceObjects "article.tex" "fnv1a64:5decbd7a85351c41" with GapSubterminalSliceObjects.vocabulary
