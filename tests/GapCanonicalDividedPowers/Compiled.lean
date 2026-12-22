import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorial identities for canonical divided powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalDividedPowers/article.tex --lean tests/GapCanonicalDividedPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalDividedPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalDividedPowers "article.tex" "fnv1a64:f703ed3af4020434" with GapCanonicalDividedPowers.vocabulary
