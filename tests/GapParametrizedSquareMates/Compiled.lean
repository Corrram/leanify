import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mates of lifting squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapParametrizedSquareMates/article.tex --lean tests/GapParametrizedSquareMates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParametrizedSquareMates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParametrizedSquareMates "article.tex" "fnv1a64:a6369eca3668cef3" with GapParametrizedSquareMates.vocabulary
