import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the fiber comparison for a local site.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalSitePointFiberNaturality/article.tex --lean tests/GapLocalSitePointFiberNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalSitePointFiberNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalSitePointFiberNaturality "article.tex" "fnv1a64:4f4fde14d477079e" with GapLocalSitePointFiberNaturality.vocabulary
