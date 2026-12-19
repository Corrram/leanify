import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The split projection of a coequalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitCoequalizerSection/article.tex --lean tests/GapSplitCoequalizerSection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitCoequalizerSection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitCoequalizerSection "article.tex" "fnv1a64:2ebcb7ea13f95207" with GapSplitCoequalizerSection.vocabulary
