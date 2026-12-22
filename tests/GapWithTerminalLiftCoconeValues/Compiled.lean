import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the cocone legs after adjoining a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithTerminalLiftCoconeValues/article.tex --lean tests/GapWithTerminalLiftCoconeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithTerminalLiftCoconeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithTerminalLiftCoconeValues "article.tex" "fnv1a64:5b09b094d2cad4fa" with GapWithTerminalLiftCoconeValues.vocabulary
