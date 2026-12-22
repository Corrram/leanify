import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Blocks and transversals.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupBlocks/article.tex --lean tests/GapGroupBlocks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupBlocks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupBlocks "article.tex" "fnv1a64:bb4f9fb9a7186709" with GapGroupBlocks.vocabulary
