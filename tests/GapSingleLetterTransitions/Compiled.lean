import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reading one letter.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleLetterTransitions/article.tex --lean tests/GapSingleLetterTransitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleLetterTransitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleLetterTransitions "article.tex" "fnv1a64:92a7b49824b705fc" with GapSingleLetterTransitions.vocabulary
