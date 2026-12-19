import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pasting universal left extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalPastingOfLeftExtensions/article.tex --lean tests/GapUniversalPastingOfLeftExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalPastingOfLeftExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalPastingOfLeftExtensions "article.tex" "fnv1a64:4e0cbc23e9d34b58" with GapUniversalPastingOfLeftExtensions.vocabulary
