import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and families of quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientFamilies/article.tex --lean tests/GapQuotientFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientFamilies "article.tex" "fnv1a64:ac59b661daaf9cce" with GapQuotientFamilies.vocabulary
