import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapShapeHomotopyExtension/article.tex --lean tests/GapShapeHomotopyExtension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShapeHomotopyExtension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShapeHomotopyExtension "article.tex" "fnv1a64:58cd0ce68315e352" with GapShapeHomotopyExtension.vocabulary
