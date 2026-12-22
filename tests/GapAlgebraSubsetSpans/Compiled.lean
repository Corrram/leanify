import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Spans of products.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraSubsetSpans/article.tex --lean tests/GapAlgebraSubsetSpans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraSubsetSpans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraSubsetSpans "article.tex" "fnv1a64:0f553a5cfa41ccfe" with GapAlgebraSubsetSpans.vocabulary
