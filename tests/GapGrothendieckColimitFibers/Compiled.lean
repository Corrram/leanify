import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Computing a fiberwise colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckColimitFibers/article.tex --lean tests/GapGrothendieckColimitFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckColimitFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckColimitFibers "article.tex" "fnv1a64:56df36dff1fc4ee4" with GapGrothendieckColimitFibers.vocabulary
