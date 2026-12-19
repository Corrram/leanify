import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit subgroups of submonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidUnitGroups/article.tex --lean tests/GapSubmonoidUnitGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidUnitGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidUnitGroups "article.tex" "fnv1a64:ec7cc953bc55ee15" with GapSubmonoidUnitGroups.vocabulary
