import GapDeviceY14.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceY14.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceY14 "article.tex" using GapDeviceY14.Proofs
