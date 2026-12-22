import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions into a formal coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCofanComponents/article.tex --lean tests/GapFormalCofanComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCofanComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCofanComponents "article.tex" "fnv1a64:b19c2d7e44fdf5bb" with GapFormalCofanComponents.vocabulary
