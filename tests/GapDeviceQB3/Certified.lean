import GapDeviceQB3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQB3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQB3 "article.tex" using GapDeviceQB3.Proofs
