import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial representatives of power series classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistinguishedQuotients/article.tex --lean tests/GapDistinguishedQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistinguishedQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistinguishedQuotients "article.tex" "fnv1a64:c6ca3896dd08dfdd" with GapDistinguishedQuotients.vocabulary
