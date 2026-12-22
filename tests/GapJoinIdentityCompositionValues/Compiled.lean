import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition with identities in a categorical join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinIdentityCompositionValues/article.tex --lean tests/GapJoinIdentityCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinIdentityCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinIdentityCompositionValues "article.tex" "fnv1a64:dc221b2737b17223" with GapJoinIdentityCompositionValues.vocabulary
