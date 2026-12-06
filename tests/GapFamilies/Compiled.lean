import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families indexed by a set, written (A_i)_{i in I}, their unions and intersections, unions of sets of subsets, and properties of families and of sets of subsets from Mathlib.
Regenerate the pin with

    lake exe leanify prepare tests/GapFamilies/article.tex --lean tests/GapFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFamilies "article.tex" "fnv1a64:7252f71c73d1055c" with GapFamilies.vocabulary
