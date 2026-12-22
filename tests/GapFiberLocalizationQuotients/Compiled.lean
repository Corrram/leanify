import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localizing a fiber at a prime.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberLocalizationQuotients/article.tex --lean tests/GapFiberLocalizationQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberLocalizationQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberLocalizationQuotients "article.tex" "fnv1a64:56ebc590936159ca" with GapFiberLocalizationQuotients.vocabulary
