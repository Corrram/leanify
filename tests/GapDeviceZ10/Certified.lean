import GapDeviceZ10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ10 "article.tex" using GapDeviceZ10.Proofs
