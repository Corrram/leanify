import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free condensed abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSolidificationNaturality/article.tex --lean tests/GapSolidificationNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSolidificationNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSolidificationNaturality "article.tex" "fnv1a64:17b653d86c8e41ef" with GapSolidificationNaturality.vocabulary
