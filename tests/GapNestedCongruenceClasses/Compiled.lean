import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classes modulo nested congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedCongruenceClasses/article.tex --lean tests/GapNestedCongruenceClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedCongruenceClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedCongruenceClasses "article.tex" "fnv1a64:35bedbcb4bb9e844" with GapNestedCongruenceClasses.vocabulary
