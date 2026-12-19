import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism assembled in the core recovers the original map.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoreIsomorphismValues/article.tex --lean tests/GapCoreIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoreIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoreIsomorphismValues "article.tex" "fnv1a64:074ac291643c94a7" with GapCoreIsomorphismValues.vocabulary
