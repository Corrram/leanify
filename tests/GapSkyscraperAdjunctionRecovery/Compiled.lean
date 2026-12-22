import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery by skyscraper adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkyscraperAdjunctionRecovery/article.tex --lean tests/GapSkyscraperAdjunctionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkyscraperAdjunctionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkyscraperAdjunctionRecovery "article.tex" "fnv1a64:7650f9c555b1baf2" with GapSkyscraperAdjunctionRecovery.vocabulary
