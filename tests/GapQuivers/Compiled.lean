import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Charted spaces over a model space, quivers and their properties, perfect rings and the Fermat equation at an exponent.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuivers/article.tex --lean tests/GapQuivers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuivers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuivers "article.tex" "fnv1a64:d5201f8b189ea868" with GapQuivers.vocabulary
