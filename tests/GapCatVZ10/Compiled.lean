import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The category of the functors between two categories of the article, written $\mathrm{Fun}(D,E)$, as a type that the reading builds and the Lean statement writes as Mathlib's `D ⥤ E` (full Mathlib support, batch VZ, checkpoint 5): its morphisms are the natural transformations, an object `X` is applied as a functor (`X(c)`, `X(g)`) and a morphism `\alpha` by its components (`\alpha_c`, `\alpha(c)`), a functor `F\colon C\to\mathrm{Fun}(D,E)` is a functor of two variables (`F(c)(d)`), and categories of functors nest (`\mathrm{Fun}(C,\mathrm{Fun}(D,E))`) and take opposites (`\mathrm{Fun}(C^{\mathrm{op}},D)`, presheaves with values in a category of the article). Then the rows of the ledger that need it: tensoring on the left and on the right of a monoidal category as functors into its category of endofunctors, and the left and right adjoints of evaluation at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ10/article.tex --lean tests/GapCatVZ10/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ10.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ10 "article.tex" "fnv1a64:8880ec555e94b70e" with GapCatVZ10.vocabulary
