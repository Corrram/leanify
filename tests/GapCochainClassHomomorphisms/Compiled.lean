import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Passing to cohomology classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainClassHomomorphisms/article.tex --lean tests/GapCochainClassHomomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainClassHomomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainClassHomomorphisms "article.tex" "fnv1a64:f3120ba7675e09b0" with GapCochainClassHomomorphisms.vocabulary
