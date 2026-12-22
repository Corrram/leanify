import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Permutations commuting with a translation.
Regenerate the pin with

    lake exe leanify prepare tests/GapTranslationCentralizerActions/article.tex --lean tests/GapTranslationCentralizerActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTranslationCentralizerActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTranslationCentralizerActions "article.tex" "fnv1a64:fe229048d0c310f2" with GapTranslationCentralizerActions.vocabulary
