import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, batch VZ, checkpoint 2) said through the categories, functors and classes of batch U: closure properties of classes of objects (finite limits and colimits, binary products and coproducts, tensor unit and tensor products, internal homs, orthogonality, inheritance along morphisms), classes of morphisms stable under braiding, unitors, associators and inverses, functorial factorizations, colocal objects, morphisms equalized by a localization, functors preserving pullbacks along coproduct inclusions and effective epimorphic families, fibered functors, pointwise derived functors, and morphisms of abelian categories and of a subobject classifier.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ5/article.tex --lean tests/GapCatVZ5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ5 "article.tex" "fnv1a64:2c9d56c0bbdbe180" with GapCatVZ5.vocabulary
