import GapDeviceZ3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ3 "article.tex" using GapDeviceZ3.Proofs
