import GapDeviceY3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY3 "article.tex" using GapDeviceY3.Proofs
