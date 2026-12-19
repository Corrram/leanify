import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first variable of a whiskered trifunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapTripleWhiskeringFirstComponentValues/article.tex --lean tests/GapTripleWhiskeringFirstComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTripleWhiskeringFirstComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTripleWhiskeringFirstComponentValues "article.tex" "fnv1a64:d8f9e70daffcb561" with GapTripleWhiskeringFirstComponentValues.vocabulary
