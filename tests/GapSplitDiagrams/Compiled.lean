import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Split diagrams and reflexive coforks.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitDiagrams/article.tex --lean tests/GapSplitDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitDiagrams "article.tex" "fnv1a64:c80b77d341f9fbe3" with GapSplitDiagrams.vocabulary
