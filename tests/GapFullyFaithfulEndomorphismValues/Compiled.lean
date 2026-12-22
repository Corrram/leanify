import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fully faithful functors preserve multiplication of endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullyFaithfulEndomorphismValues/article.tex --lean tests/GapFullyFaithfulEndomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullyFaithfulEndomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullyFaithfulEndomorphismValues "article.tex" "fnv1a64:2f67029d9c198e07" with GapFullyFaithfulEndomorphismValues.vocabulary
