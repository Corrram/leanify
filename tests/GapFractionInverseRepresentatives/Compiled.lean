import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fractions representing an inverse.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionInverseRepresentatives/article.tex --lean tests/GapFractionInverseRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionInverseRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionInverseRepresentatives "article.tex" "fnv1a64:89d7d42f6a5c53f5" with GapFractionInverseRepresentatives.vocabulary
