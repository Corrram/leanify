import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the first coproduct inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitBiconePresentations/article.tex --lean tests/GapColimitBiconePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitBiconePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitBiconePresentations "article.tex" "fnv1a64:b84924fa29cf91ba" with GapColimitBiconePresentations.vocabulary
