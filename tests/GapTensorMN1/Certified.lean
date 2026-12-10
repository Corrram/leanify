import GapTensorMN1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorMN1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorMN1 "article.tex" using GapTensorMN1.Proofs
