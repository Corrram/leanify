import GapArithmetic4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArithmetic4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArithmetic4 "article.tex" using GapArithmetic4.Proofs
