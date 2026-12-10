import GapDeviceQB4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQB4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQB4 "article.tex" using GapDeviceQB4.Proofs
