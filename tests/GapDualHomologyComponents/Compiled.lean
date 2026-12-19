import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology and cycles of opposite complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualHomologyComponents/article.tex --lean tests/GapDualHomologyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualHomologyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualHomologyComponents "article.tex" "fnv1a64:7501f97882c5f6ad" with GapDualHomologyComponents.vocabulary
