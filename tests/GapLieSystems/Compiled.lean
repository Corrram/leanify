import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie extensions and rack constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieSystems/article.tex --lean tests/GapLieSystems/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieSystems.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieSystems "article.tex" "fnv1a64:d38093d7d87224c9" with GapLieSystems.vocabulary
