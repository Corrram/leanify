import GapBinaryBicones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryBicones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryBicones "article.tex" using GapBinaryBicones.Proofs
