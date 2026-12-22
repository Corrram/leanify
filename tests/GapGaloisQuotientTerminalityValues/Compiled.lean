import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terminality of the automorphism quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisQuotientTerminalityValues/article.tex --lean tests/GapGaloisQuotientTerminalityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisQuotientTerminalityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisQuotientTerminalityValues "article.tex" "fnv1a64:13de223fc03b407f" with GapGaloisQuotientTerminalityValues.vocabulary
