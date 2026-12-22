import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quotients of group extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulExtensionQuotients/article.tex --lean tests/GapMulExtensionQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulExtensionQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulExtensionQuotients "article.tex" "fnv1a64:abbe66a99c883d66" with GapMulExtensionQuotients.vocabulary
