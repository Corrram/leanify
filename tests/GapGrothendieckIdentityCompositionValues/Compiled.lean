import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity arrows in the Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckIdentityCompositionValues/article.tex --lean tests/GapGrothendieckIdentityCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckIdentityCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckIdentityCompositionValues "article.tex" "fnv1a64:35e328fc2851c237" with GapGrothendieckIdentityCompositionValues.vocabulary
