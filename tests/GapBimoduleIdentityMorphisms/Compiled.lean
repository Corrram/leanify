import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bimodule identities and underlying maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleIdentityMorphisms/article.tex --lean tests/GapBimoduleIdentityMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleIdentityMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleIdentityMorphisms "article.tex" "fnv1a64:0a53423622dac597" with GapBimoduleIdentityMorphisms.vocabulary
