import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoining an endpoint by ordered sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapLexicographicEndpoints/article.tex --lean tests/GapLexicographicEndpoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLexicographicEndpoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLexicographicEndpoints "article.tex" "fnv1a64:86cc50fbab385e97" with GapLexicographicEndpoints.vocabulary
