import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Turning a costructured arrow into an opposite structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredOppositeMapValues/article.tex --lean tests/GapCostructuredOppositeMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredOppositeMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredOppositeMapValues "article.tex" "fnv1a64:a113d3a8624ab487" with GapCostructuredOppositeMapValues.vocabulary
