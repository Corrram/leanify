import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing pullbacks on slice sites.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceSheafComposition/article.tex --lean tests/GapSliceSheafComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceSheafComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceSheafComposition "article.tex" "fnv1a64:3259390bc947c5be" with GapSliceSheafComposition.vocabulary
