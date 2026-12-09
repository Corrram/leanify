import GapDeviceY10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY10 "article.tex" using GapDeviceY10.Proofs
