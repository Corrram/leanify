import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Idempotence of the Karoubi envelope.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedKaroubiProjectors/article.tex --lean tests/GapNestedKaroubiProjectors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedKaroubiProjectors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedKaroubiProjectors "article.tex" "fnv1a64:f81af2d008c160d1" with GapNestedKaroubiProjectors.vocabulary
