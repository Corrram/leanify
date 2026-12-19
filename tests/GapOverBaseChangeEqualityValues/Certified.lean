import GapOverBaseChangeEqualityValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOverBaseChangeEqualityValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOverBaseChangeEqualityValues "article.tex" using GapOverBaseChangeEqualityValues.Proofs
