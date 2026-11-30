import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the subsets of a group and of a ring that Mathlib has as structures, in the field `types`: subgroups, normal subgroups, ideals and subrings are sets of elements that are the set of a `Subgroup`, an `Ideal`, a `Subring`; with the order of a group and of an element, the index, the centre, kernels, units. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeSubs/article.tex --lean tests/TypeSubs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeSubs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeSubs "article.tex" "fnv1a64:ec7ab7c79bf27756" with TypeSubs.vocabulary
