import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a constant diagram along a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantWhiskeringLeftValues/article.tex --lean tests/GapConstantWhiskeringLeftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantWhiskeringLeftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantWhiskeringLeftValues "article.tex" "fnv1a64:5d52e69a3f78a581" with GapConstantWhiskeringLeftValues.vocabulary
