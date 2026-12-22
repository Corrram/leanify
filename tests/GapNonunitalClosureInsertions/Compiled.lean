import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Closure of nonunital subrings and subsemirings.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalClosureInsertions/article.tex --lean tests/GapNonunitalClosureInsertions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalClosureInsertions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalClosureInsertions "article.tex" "fnv1a64:aca19bb4a5cf0d15" with GapNonunitalClosureInsertions.vocabulary
