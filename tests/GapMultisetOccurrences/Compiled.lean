import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enumerating repeated occurrences.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultisetOccurrences/article.tex --lean tests/GapMultisetOccurrences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultisetOccurrences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultisetOccurrences "article.tex" "fnv1a64:7bf0a82a55bc33b5" with GapMultisetOccurrences.vocabulary
