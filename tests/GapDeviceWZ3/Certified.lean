import GapDeviceWZ3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceWZ3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceWZ3 "article.tex" using GapDeviceWZ3.Proofs
