import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Determinization and Boolean operations on languages.
Regenerate the pin with

    lake exe leanify prepare tests/GapAutomataLanguages/article.tex --lean tests/GapAutomataLanguages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAutomataLanguages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAutomataLanguages "article.tex" "fnv1a64:1b8ef2a4fbc1a49e" with GapAutomataLanguages.vocabulary
