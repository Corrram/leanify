import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The split inclusion of an equalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitEqualizerRetraction/article.tex --lean tests/GapSplitEqualizerRetraction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitEqualizerRetraction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitEqualizerRetraction "article.tex" "fnv1a64:aa8dd523293eeb71" with GapSplitEqualizerRetraction.vocabulary
