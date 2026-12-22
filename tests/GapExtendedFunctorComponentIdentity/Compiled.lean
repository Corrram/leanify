import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity preservation for extension to the Karoubi envelope.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedFunctorComponentIdentity/article.tex --lean tests/GapExtendedFunctorComponentIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedFunctorComponentIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedFunctorComponentIdentity "article.tex" "fnv1a64:2fc869e6639f78b3" with GapExtendedFunctorComponentIdentity.vocabulary
