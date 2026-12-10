import GapDeviceQB5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceQB5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceQB5 "article.tex" using GapDeviceQB5.Proofs
