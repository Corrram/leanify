import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating topologies on small sites.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallSiteGeneration/article.tex --lean tests/GapSmallSiteGeneration/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallSiteGeneration.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallSiteGeneration "article.tex" "fnv1a64:adcb81c7f6d084e3" with GapSmallSiteGeneration.vocabulary
