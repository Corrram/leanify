import GapArithmeticHeights.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArithmeticHeights.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArithmeticHeights "article.tex" using GapArithmeticHeights.Proofs
