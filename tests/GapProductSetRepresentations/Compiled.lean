import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cartesian products.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductSetRepresentations/article.tex --lean tests/GapProductSetRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductSetRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductSetRepresentations "article.tex" "fnv1a64:2bb6a9baf3167558" with GapProductSetRepresentations.vocabulary
