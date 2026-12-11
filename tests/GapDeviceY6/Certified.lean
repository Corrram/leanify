import GapDeviceY6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY6 "article.tex" using GapDeviceY6.Proofs
