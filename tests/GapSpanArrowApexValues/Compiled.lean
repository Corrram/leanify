import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Apex of the arrow determined by a span.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpanArrowApexValues/article.tex --lean tests/GapSpanArrowApexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpanArrowApexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpanArrowApexValues "article.tex" "fnv1a64:6be0c59dcade442d" with GapSpanArrowApexValues.vocabulary
