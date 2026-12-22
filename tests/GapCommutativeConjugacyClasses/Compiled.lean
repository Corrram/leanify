import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugacy in commutative monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeConjugacyClasses/article.tex --lean tests/GapCommutativeConjugacyClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeConjugacyClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeConjugacyClasses "article.tex" "fnv1a64:8cfc4abf99d2cbbf" with GapCommutativeConjugacyClasses.vocabulary
