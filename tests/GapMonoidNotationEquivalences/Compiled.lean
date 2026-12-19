import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monoid categories in additive and multiplicative notation.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidNotationEquivalences/article.tex --lean tests/GapMonoidNotationEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidNotationEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidNotationEquivalences "article.tex" "fnv1a64:3e55c24949b4d2f4" with GapMonoidNotationEquivalences.vocabulary
