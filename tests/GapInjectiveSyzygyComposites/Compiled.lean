import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite with the injective syzygy map vanishes.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveSyzygyComposites/article.tex --lean tests/GapInjectiveSyzygyComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveSyzygyComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveSyzygyComposites "article.tex" "fnv1a64:2969897a3a9f05ed" with GapInjectiveSyzygyComposites.vocabulary
