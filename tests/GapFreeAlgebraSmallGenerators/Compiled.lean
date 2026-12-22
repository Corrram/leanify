import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free rings on zero or one generator.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeAlgebraSmallGenerators/article.tex --lean tests/GapFreeAlgebraSmallGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeAlgebraSmallGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeAlgebraSmallGenerators "article.tex" "fnv1a64:8f9dbc154ea00298" with GapFreeAlgebraSmallGenerators.vocabulary
