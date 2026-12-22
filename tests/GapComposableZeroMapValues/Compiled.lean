import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A transformation between diagrams of length zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposableZeroMapValues/article.tex --lean tests/GapComposableZeroMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposableZeroMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposableZeroMapValues "article.tex" "fnv1a64:42c224679ff83184" with GapComposableZeroMapValues.vocabulary
