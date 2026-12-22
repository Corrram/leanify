import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vertical composition from reversed naturality squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedNaturalityComposites/article.tex --lean tests/GapReversedNaturalityComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedNaturalityComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedNaturalityComposites "article.tex" "fnv1a64:98880e7b33ba37ea" with GapReversedNaturalityComposites.vocabulary
