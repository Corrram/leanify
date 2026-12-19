import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity on a set with two distinguished points.
Regenerate the pin with

    lake exe leanify prepare tests/GapBipointedIdentityValues/article.tex --lean tests/GapBipointedIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBipointedIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBipointedIdentityValues "article.tex" "fnv1a64:8c3cdbed998e85f9" with GapBipointedIdentityValues.vocabulary
