import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intersections of normal subgroups of finite index.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalFiniteMeets/article.tex --lean tests/GapNormalFiniteMeets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalFiniteMeets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalFiniteMeets "article.tex" "fnv1a64:64c06fef2b1423f7" with GapNormalFiniteMeets.vocabulary
