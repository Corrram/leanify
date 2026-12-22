import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences on submodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedModuleEquivalences/article.tex --lean tests/GapInducedModuleEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedModuleEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedModuleEquivalences "article.tex" "fnv1a64:c3a489e47812ed87" with GapInducedModuleEquivalences.vocabulary
