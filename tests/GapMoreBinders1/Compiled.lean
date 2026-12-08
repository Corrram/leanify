import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Entries of four types (two maps, two families, scalars as the fourth), relations of four morphisms, one class naming two other types, product types in entries, families of sets of subsets, sequences of real functions, functions at the rational numbers.
Regenerate the pin with

    lake exe leanify prepare tests/GapMoreBinders1/article.tex --lean tests/GapMoreBinders1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMoreBinders1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMoreBinders1 "article.tex" "fnv1a64:fb72eee8e30a9c03" with GapMoreBinders1.vocabulary
