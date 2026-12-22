import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dense open domains of partial maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeDomainsData/article.tex --lean tests/GapSchemeDomainsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeDomainsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeDomainsData "article.tex" "fnv1a64:36e577fb856e069b" with GapSchemeDomainsData.vocabulary
