import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complete types.
Regenerate the pin with

    lake exe leanify prepare tests/GapMaximalTheoryExtensions/article.tex --lean tests/GapMaximalTheoryExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMaximalTheoryExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMaximalTheoryExtensions "article.tex" "fnv1a64:e98c69d3d4e3ac21" with GapMaximalTheoryExtensions.vocabulary
