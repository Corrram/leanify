import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The connecting maps commute with a transformation of homology pretheories.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyBoundaryComparison/article.tex --lean tests/GapHomologyBoundaryComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyBoundaryComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyBoundaryComparison "article.tex" "fnv1a64:c95692dd990da094" with GapHomologyBoundaryComparison.vocabulary
