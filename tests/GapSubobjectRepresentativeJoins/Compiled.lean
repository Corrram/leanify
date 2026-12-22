import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two arrows into a join of monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectRepresentativeJoins/article.tex --lean tests/GapSubobjectRepresentativeJoins/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectRepresentativeJoins.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectRepresentativeJoins "article.tex" "fnv1a64:e6569e1828f13353" with GapSubobjectRepresentativeJoins.vocabulary
