import GapDeviceZ6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ6 "article.tex" using GapDeviceZ6.Proofs
