import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Symmetry of pullbacks and pushouts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricSpans/article.tex --lean tests/GapSymmetricSpans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricSpans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricSpans "article.tex" "fnv1a64:d8f2f4478ef9a26d" with GapSymmetricSpans.vocabulary
