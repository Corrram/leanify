import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms in a fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberEndomorphisms/article.tex --lean tests/GapFiberEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberEndomorphisms "article.tex" "fnv1a64:202dcba1b84ada5d" with GapFiberEndomorphisms.vocabulary
