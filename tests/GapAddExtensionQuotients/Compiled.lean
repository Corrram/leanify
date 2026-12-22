import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quotients of group extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddExtensionQuotients/article.tex --lean tests/GapAddExtensionQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddExtensionQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddExtensionQuotients "article.tex" "fnv1a64:f99edb2349c121cc" with GapAddExtensionQuotients.vocabulary
