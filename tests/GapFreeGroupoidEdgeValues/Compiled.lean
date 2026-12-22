import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversal of a positive edge path.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidEdgeValues/article.tex --lean tests/GapFreeGroupoidEdgeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidEdgeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidEdgeValues "article.tex" "fnv1a64:798622da59cbd7ce" with GapFreeGroupoidEdgeValues.vocabulary
