import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of structured order maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredOrderMapValues/article.tex --lean tests/GapStructuredOrderMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredOrderMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredOrderMapValues "article.tex" "fnv1a64:44c012b10e97dafb" with GapStructuredOrderMapValues.vocabulary
