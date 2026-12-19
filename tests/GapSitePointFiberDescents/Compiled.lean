import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a map on a presheaf fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointFiberDescents/article.tex --lean tests/GapSitePointFiberDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointFiberDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointFiberDescents "article.tex" "fnv1a64:f238970d7b440d8b" with GapSitePointFiberDescents.vocabulary
