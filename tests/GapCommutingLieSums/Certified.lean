import GapCommutingLieSums.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommutingLieSums.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommutingLieSums "article.tex" using GapCommutingLieSums.Proofs
