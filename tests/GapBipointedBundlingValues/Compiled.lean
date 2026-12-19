import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling a ordered point pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapBipointedBundlingValues/article.tex --lean tests/GapBipointedBundlingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBipointedBundlingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBipointedBundlingValues "article.tex" "fnv1a64:2596b32cb046cb6f" with GapBipointedBundlingValues.vocabulary
