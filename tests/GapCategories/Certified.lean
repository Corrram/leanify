import GapCategories.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategories.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategories "article.tex" using GapCategories.Proofs
