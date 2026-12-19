import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Decomposing normal words in amalgams.
Regenerate the pin with

    lake exe leanify prepare tests/GapAmalgamFactorSplits/article.tex --lean tests/GapAmalgamFactorSplits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAmalgamFactorSplits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAmalgamFactorSplits "article.tex" "fnv1a64:a0b7de0286367daf" with GapAmalgamFactorSplits.vocabulary
