import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Overlaps of a family of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalHypercoverOverlap/article.tex --lean tests/GapCanonicalHypercoverOverlap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalHypercoverOverlap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalHypercoverOverlap "article.tex" "fnv1a64:f673bccf9473bcf8" with GapCanonicalHypercoverOverlap.vocabulary
