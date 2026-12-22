import GapAlternatingComplexHomology.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlternatingComplexHomology.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlternatingComplexHomology "article.tex" using GapAlternatingComplexHomology.Proofs
