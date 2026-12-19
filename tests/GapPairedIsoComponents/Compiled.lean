import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a product of natural isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedIsoComponents/article.tex --lean tests/GapPairedIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedIsoComponents "article.tex" "fnv1a64:db20bf942f2f0f9f" with GapPairedIsoComponents.vocabulary
