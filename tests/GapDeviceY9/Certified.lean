import GapDeviceY9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY9 "article.tex" using GapDeviceY9.Proofs
