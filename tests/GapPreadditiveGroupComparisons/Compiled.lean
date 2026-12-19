import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutative group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreadditiveGroupComparisons/article.tex --lean tests/GapPreadditiveGroupComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreadditiveGroupComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreadditiveGroupComparisons "article.tex" "fnv1a64:f090ccdd00b0bbcf" with GapPreadditiveGroupComparisons.vocabulary
