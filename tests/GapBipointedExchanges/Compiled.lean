import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exchanging the two distinguished points.
Regenerate the pin with

    lake exe leanify prepare tests/GapBipointedExchanges/article.tex --lean tests/GapBipointedExchanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBipointedExchanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBipointedExchanges "article.tex" "fnv1a64:9ffdc01c8180ff0a" with GapBipointedExchanges.vocabulary
