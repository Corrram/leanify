import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Section rings on open subsets of Proj.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveSectionRings/article.tex --lean tests/GapProjectiveSectionRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveSectionRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveSectionRings "article.tex" "fnv1a64:5432bb50d5228dc7" with GapProjectiveSectionRings.vocabulary
