import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lengths of adjoint root strings.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointRootStrings/article.tex --lean tests/GapAdjointRootStrings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointRootStrings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointRootStrings "article.tex" "fnv1a64:33be1b64f991717a" with GapAdjointRootStrings.vocabulary
