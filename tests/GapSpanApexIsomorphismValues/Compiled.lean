import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism of spans from a compatible apex isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpanApexIsomorphismValues/article.tex --lean tests/GapSpanApexIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpanApexIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpanApexIsomorphismValues "article.tex" "fnv1a64:88643977ab5ff3d8" with GapSpanApexIsomorphismValues.vocabulary
