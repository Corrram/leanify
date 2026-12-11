import GapDeviceY13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY13 "article.tex" using GapDeviceY13.Proofs
