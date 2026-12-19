import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite with the projective syzygy map vanishes.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveSyzygyComposites/article.tex --lean tests/GapProjectiveSyzygyComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveSyzygyComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveSyzygyComposites "article.tex" "fnv1a64:c8923832b77bdc84" with GapProjectiveSyzygyComposites.vocabulary
