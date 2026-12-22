import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Powers of formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCechActions/article.tex --lean tests/GapFormalCechActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCechActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCechActions "article.tex" "fnv1a64:07b8ffdaf767bdf2" with GapFormalCechActions.vocabulary
