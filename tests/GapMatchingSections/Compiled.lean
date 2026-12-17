import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families of maps and sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatchingSections/article.tex --lean tests/GapMatchingSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatchingSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatchingSections "article.tex" "fnv1a64:26a5274b7b84e4a0" with GapMatchingSections.vocabulary
