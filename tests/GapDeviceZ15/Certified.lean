import GapDeviceZ15.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceZ15.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceZ15 "article.tex" using GapDeviceZ15.Proofs
