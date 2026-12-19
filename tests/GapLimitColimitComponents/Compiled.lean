import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the limit and colimit comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitColimitComponents/article.tex --lean tests/GapLimitColimitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitColimitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitColimitComponents "article.tex" "fnv1a64:9880af634233c815" with GapLimitColimitComponents.vocabulary
