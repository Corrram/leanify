import GapTensorMN2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorMN2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorMN2 "article.tex" using GapTensorMN2.Proofs
