import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical generators in presented monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedGeneratorClasses/article.tex --lean tests/GapPresentedGeneratorClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedGeneratorClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedGeneratorClasses "article.tex" "fnv1a64:df0ec80db33777d3" with GapPresentedGeneratorClasses.vocabulary
