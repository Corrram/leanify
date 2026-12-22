import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the topology preserves the underlying presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensiveSheafUnderlyingValues/article.tex --lean tests/GapExtensiveSheafUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensiveSheafUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensiveSheafUnderlyingValues "article.tex" "fnv1a64:3d12ffe100541d82" with GapExtensiveSheafUnderlyingValues.vocabulary
