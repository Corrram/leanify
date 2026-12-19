import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying component of a lifted monoid isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonNaturalIsomorphismValues/article.tex --lean tests/GapMonNaturalIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonNaturalIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonNaturalIsomorphismValues "article.tex" "fnv1a64:81a3c2c828efbcaa" with GapMonNaturalIsomorphismValues.vocabulary
