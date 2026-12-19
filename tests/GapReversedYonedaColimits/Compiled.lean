import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representable colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedYonedaColimits/article.tex --lean tests/GapReversedYonedaColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedYonedaColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedYonedaColimits "article.tex" "fnv1a64:23f9cb04d1f60bbc" with GapReversedYonedaColimits.vocabulary
