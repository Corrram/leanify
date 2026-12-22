import GapFirstOrderImages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFirstOrderImages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFirstOrderImages "article.tex" using GapFirstOrderImages.Proofs
