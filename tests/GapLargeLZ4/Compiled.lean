import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about Grothendieck topologies (Mathlib `CategoryTheory.GrothendieckTopology C`, `Subcanonical`, the order of the topologies), read as variables on a category that the article binds: `Let $J$ be a Grothendieck topology on $C$.`
Regenerate the pin with

    lake exe leanify prepare tests/GapLargeLZ4/article.tex --lean tests/GapLargeLZ4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLargeLZ4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLargeLZ4 "article.tex" "fnv1a64:5d36e4ea3b2d5ba8" with GapLargeLZ4.vocabulary
