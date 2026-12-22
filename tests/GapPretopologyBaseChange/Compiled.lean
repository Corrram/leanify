import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stability of a covering family under pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapPretopologyBaseChange/article.tex --lean tests/GapPretopologyBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPretopologyBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPretopologyBaseChange "article.tex" "fnv1a64:5bbfe33454ae556c" with GapPretopologyBaseChange.vocabulary
