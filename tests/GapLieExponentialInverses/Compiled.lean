import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie derivations and the exponential.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieExponentialInverses/article.tex --lean tests/GapLieExponentialInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieExponentialInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieExponentialInverses "article.tex" "fnv1a64:db31c3aaebfea0b2" with GapLieExponentialInverses.vocabulary
