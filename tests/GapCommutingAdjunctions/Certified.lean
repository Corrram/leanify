import GapCommutingAdjunctions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommutingAdjunctions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommutingAdjunctions "article.tex" using GapCommutingAdjunctions.Proofs
