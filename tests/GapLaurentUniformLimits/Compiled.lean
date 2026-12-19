import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of uniform completions of rational functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaurentUniformLimits/article.tex --lean tests/GapLaurentUniformLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaurentUniformLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaurentUniformLimits "article.tex" "fnv1a64:34a4e21a55d2b8e2" with GapLaurentUniformLimits.vocabulary
