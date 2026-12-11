import GapDeviceY4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY4 "article.tex" using GapDeviceY4.Proofs
