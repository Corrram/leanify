import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cauchy sequences and their completion classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdicSequenceMaps/article.tex --lean tests/GapAdicSequenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdicSequenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdicSequenceMaps "article.tex" "fnv1a64:793ef24e1a90cd12" with GapAdicSequenceMaps.vocabulary
