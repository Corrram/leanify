import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Walks along the factors of a Cartesian product.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphProductWalks/article.tex --lean tests/GapGraphProductWalks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphProductWalks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphProductWalks "article.tex" "fnv1a64:03068d2681cf6510" with GapGraphProductWalks.vocabulary
