import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of chain maps and triangle morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexComponents/article.tex --lean tests/GapComplexComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexComponents "article.tex" "fnv1a64:713e90cfe3fe331d" with GapComplexComponents.vocabulary
