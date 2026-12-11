import GapDeviceY8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY8 "article.tex" using GapDeviceY8.Proofs
