import GapDeviceZ1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ1 "article.tex" using GapDeviceZ1.Proofs
