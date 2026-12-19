import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first map after prefixing a chain.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrependedChainArrows/article.tex --lean tests/GapPrependedChainArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrependedChainArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrependedChainArrows "article.tex" "fnv1a64:111207fe855ff2cf" with GapPrependedChainArrows.vocabulary
