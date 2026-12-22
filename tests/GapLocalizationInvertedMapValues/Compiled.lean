import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The isomorphism attached to an inverted map.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationInvertedMapValues/article.tex --lean tests/GapLocalizationInvertedMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationInvertedMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationInvertedMapValues "article.tex" "fnv1a64:d07b729b1e814114" with GapLocalizationInvertedMapValues.vocabulary
