import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The differential as a cocycle.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainDifferentialRepresentatives/article.tex --lean tests/GapCochainDifferentialRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainDifferentialRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainDifferentialRepresentatives "article.tex" "fnv1a64:91c1d867671db022" with GapCochainDifferentialRepresentatives.vocabulary
