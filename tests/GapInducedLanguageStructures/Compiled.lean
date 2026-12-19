import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induced structures and graphs of functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedLanguageStructures/article.tex --lean tests/GapInducedLanguageStructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedLanguageStructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedLanguageStructures "article.tex" "fnv1a64:48b22dd7814ef764" with GapInducedLanguageStructures.vocabulary
