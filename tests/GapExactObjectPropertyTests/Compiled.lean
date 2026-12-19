import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing exact functors by their preservation properties.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactObjectPropertyTests/article.tex --lean tests/GapExactObjectPropertyTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactObjectPropertyTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactObjectPropertyTests "article.tex" "fnv1a64:59620fb94963fda0" with GapExactObjectPropertyTests.vocabulary
