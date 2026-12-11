import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shadows, shatterers and slices of a set of subsets of a finite type; elements that Mathlib chooses from a proof.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetFamilies/article.tex --lean tests/GapSetFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetFamilies "article.tex" "fnv1a64:93260c90d10d2e34" with GapSetFamilies.vocabulary
