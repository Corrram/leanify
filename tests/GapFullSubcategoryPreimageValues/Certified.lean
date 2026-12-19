import GapFullSubcategoryPreimageValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFullSubcategoryPreimageValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFullSubcategoryPreimageValues "article.tex" using GapFullSubcategoryPreimageValues.Proofs
