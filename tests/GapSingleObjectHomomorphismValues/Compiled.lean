import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A monoid homomorphism acts on a one object category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectHomomorphismValues/article.tex --lean tests/GapSingleObjectHomomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectHomomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectHomomorphismValues "article.tex" "fnv1a64:ed943431f9128bb8" with GapSingleObjectHomomorphismValues.vocabulary
