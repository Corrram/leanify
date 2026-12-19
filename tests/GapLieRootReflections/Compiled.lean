import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflections and root system equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieRootReflections/article.tex --lean tests/GapLieRootReflections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieRootReflections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieRootReflections "article.tex" "fnv1a64:e032b4b09da5a214" with GapLieRootReflections.vocabulary
