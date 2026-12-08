import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniformly summable families of maps, families of elements and subsets, sequences of sets, set-valued maps, chosen countable bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapFamilies32/article.tex --lean tests/GapFamilies32/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFamilies32.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFamilies32 "article.tex" "fnv1a64:15b09ba55c1d4b3b" with GapFamilies32.vocabulary
