import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finiteness of floating point encodings.
Regenerate the pin with

    lake exe leanify prepare tests/GapFloatingPointPatterns/article.tex --lean tests/GapFloatingPointPatterns/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFloatingPointPatterns.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFloatingPointPatterns "article.tex" "fnv1a64:54c77a097f99197d" with GapFloatingPointPatterns.vocabulary
