import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sentences and terms of ordered structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedLanguageInterpretations/article.tex --lean tests/GapOrderedLanguageInterpretations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedLanguageInterpretations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedLanguageInterpretations "article.tex" "fnv1a64:2c60575059c07ba8" with GapOrderedLanguageInterpretations.vocabulary
