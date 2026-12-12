import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about cochain and chain complexes of a category (`Let $K$ be a cochain complex in $C$.`, `Let $K$ be a chain complex in $C$.`) and their morphisms (`Let $f\colon K\to L$ be a morphism.`, chain maps): the homology, cycles and opcycles in a degree where the complex has the homology there, their morphisms and the maps that a chain map induces, quasi-isomorphisms, homotopies and homotopy equivalences, single complexes, a functor applied to a complex, homotopy cofibers and mapping cones, shifts, and bounds of cochain complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomHC3/article.tex --lean tests/GapHomHC3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomHC3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomHC3 "article.tex" "fnv1a64:c94cc79056f3f17b" with GapHomHC3.vocabulary
