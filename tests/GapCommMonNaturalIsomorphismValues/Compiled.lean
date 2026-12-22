import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying component of a lifted commutative monoid isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommMonNaturalIsomorphismValues/article.tex --lean tests/GapCommMonNaturalIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommMonNaturalIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommMonNaturalIsomorphismValues "article.tex" "fnv1a64:557efaf45aea0fac" with GapCommMonNaturalIsomorphismValues.vocabulary
