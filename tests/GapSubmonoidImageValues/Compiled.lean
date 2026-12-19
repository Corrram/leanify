import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a submonoid image.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidImageValues/article.tex --lean tests/GapSubmonoidImageValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidImageValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidImageValues "article.tex" "fnv1a64:942a9098e4669f12" with GapSubmonoidImageValues.vocabulary
