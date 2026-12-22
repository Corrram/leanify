import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the Hom presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafHomComponents/article.tex --lean tests/GapPresheafHomComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafHomComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafHomComponents "article.tex" "fnv1a64:e17da7a321b9c070" with GapPresheafHomComponents.vocabulary
