import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homeomorphisms induced by scheme isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingSchemeHomeomorphisms/article.tex --lean tests/GapUnderlyingSchemeHomeomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingSchemeHomeomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingSchemeHomeomorphisms "article.tex" "fnv1a64:bb97866314b1e129" with GapUnderlyingSchemeHomeomorphisms.vocabulary
