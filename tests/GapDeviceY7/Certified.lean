import GapDeviceY7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY7 "article.tex" using GapDeviceY7.Proofs
