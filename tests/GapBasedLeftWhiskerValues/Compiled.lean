import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying transformation of left whiskering over a base.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedLeftWhiskerValues/article.tex --lean tests/GapBasedLeftWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedLeftWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedLeftWhiskerValues "article.tex" "fnv1a64:a1f428645ff3ead8" with GapBasedLeftWhiskerValues.vocabulary
