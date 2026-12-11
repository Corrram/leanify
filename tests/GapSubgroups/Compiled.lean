import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment D, round 2: more classes of groups, blocks of actions, complements, cosets and numbers of a group.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubgroups/article.tex --lean tests/GapSubgroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubgroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubgroups "article.tex" "fnv1a64:b1087225add4108f" with GapSubgroups.vocabulary
