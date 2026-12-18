import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite enumerations up to existence.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncatedEnumerationData/article.tex --lean tests/GapTruncatedEnumerationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncatedEnumerationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncatedEnumerationData "article.tex" "fnv1a64:18792a7843f93f6e" with GapTruncatedEnumerationData.vocabulary
