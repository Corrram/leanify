import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting a denominator on a principal open.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalOpenUnits/article.tex --lean tests/GapPrincipalOpenUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalOpenUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalOpenUnits "article.tex" "fnv1a64:abc6339afdc94d9d" with GapPrincipalOpenUnits.vocabulary
