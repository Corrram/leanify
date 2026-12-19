import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflection of equality under the Freyd Mitchell embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreydMitchellMapFaithfulness/article.tex --lean tests/GapFreydMitchellMapFaithfulness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreydMitchellMapFaithfulness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreydMitchellMapFaithfulness "article.tex" "fnv1a64:45c32308d180b3b9" with GapFreydMitchellMapFaithfulness.vocabulary
