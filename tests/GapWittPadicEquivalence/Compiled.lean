import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing the two-adic equivalence with the canonical maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittPadicEquivalence/article.tex --lean tests/GapWittPadicEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittPadicEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittPadicEquivalence "article.tex" "fnv1a64:4603ba949e1cdb38" with GapWittPadicEquivalence.vocabulary
