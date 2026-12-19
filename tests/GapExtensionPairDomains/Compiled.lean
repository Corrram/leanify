import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending finite partial isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionPairDomains/article.tex --lean tests/GapExtensionPairDomains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionPairDomains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionPairDomains "article.tex" "fnv1a64:3821121cd956d044" with GapExtensionPairDomains.vocabulary
