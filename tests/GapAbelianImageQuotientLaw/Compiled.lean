import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through the image determined by kernel and cokernel data.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianImageQuotientLaw/article.tex --lean tests/GapAbelianImageQuotientLaw/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianImageQuotientLaw.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianImageQuotientLaw "article.tex" "fnv1a64:3502907acb2fb1af" with GapAbelianImageQuotientLaw.vocabulary
