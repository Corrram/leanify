import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal mono factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageFactors/article.tex --lean tests/GapImageFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageFactors "article.tex" "fnv1a64:5cce735eba1c0a53" with GapImageFactors.vocabulary
