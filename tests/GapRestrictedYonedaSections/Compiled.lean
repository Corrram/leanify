import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections in a restricted Yoneda presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedYonedaSections/article.tex --lean tests/GapRestrictedYonedaSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedYonedaSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedYonedaSections "article.tex" "fnv1a64:e44c2187c5d023a0" with GapRestrictedYonedaSections.vocabulary
