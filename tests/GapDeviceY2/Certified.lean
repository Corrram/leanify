import GapDeviceY2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY2 "article.tex" using GapDeviceY2.Proofs
