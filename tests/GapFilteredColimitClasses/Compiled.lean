import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredColimitClasses/article.tex --lean tests/GapFilteredColimitClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredColimitClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredColimitClasses "article.tex" "fnv1a64:94f3f1e0c74f41f2" with GapFilteredColimitClasses.vocabulary
