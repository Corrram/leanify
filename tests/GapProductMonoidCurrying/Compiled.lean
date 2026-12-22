import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying over a product of monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductMonoidCurrying/article.tex --lean tests/GapProductMonoidCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductMonoidCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductMonoidCurrying "article.tex" "fnv1a64:e253ce746e6e1f81" with GapProductMonoidCurrying.vocabulary
