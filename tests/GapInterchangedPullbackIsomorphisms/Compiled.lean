import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchanging the pullback legs.
Regenerate the pin with

    lake exe leanify prepare tests/GapInterchangedPullbackIsomorphisms/article.tex --lean tests/GapInterchangedPullbackIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInterchangedPullbackIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInterchangedPullbackIsomorphisms "article.tex" "fnv1a64:35793aabd459130a" with GapInterchangedPullbackIsomorphisms.vocabulary
